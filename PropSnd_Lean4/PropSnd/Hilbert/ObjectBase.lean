import PropSnd.Hilbert.Object

/-!
# Round 3: shared object-level infrastructure

* `PAL`: equality and PA in the language `L` (no axiom on `T`).
* `proveInPA`: completeness for every theory containing `PAL`. A sentence holding
  in `(W, T)` for every model `W` of PA and every predicate `T` whose expansion
  satisfies the theory is provable. Unlike round 2's `proveIn`, it does not extract
  any truth clause; each use reads the clauses of its own theory.
* the model-level readings of the single clauses `atomClause`, `negClause`,
  `conjClause`.
* `FreeIn v f`: the variable `v` occurs free in `f` (replacing it has an effect),
  with its arithmetic definition `freeInDef`.
* injectivity of the code constructors.
-/

namespace PropSnd.Hilbert
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open Code

/-! ### Free occurrence -/

section free
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- The variable `v` occurs free in the formula code `f`: replacing it by some term
changes the code. -/
def FreeIn (v f : V) : Prop := ∃ r, replace v r f ≠ f

/-- The arithmetic definition of `FreeIn` (variable `v` first). -/
def freeInDef : Semisentence ℒₒᵣ 2 := “v p. ∃ r g, !(ternaryApp subProg) g v r p ∧ g ≠ p”

theorem eval_freeInDef (v p : V) :
    Semiformula.Evalbm V ![v, p] freeInDef ↔ FreeIn v p := by
  simp [freeInDef, FreeIn, subProg]

theorem freeIn_neg {v f : V} (h : FreeIn v f) : FreeIn v (Code.neg f) := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, fun e => hr (neg_inj (by simpa using e))⟩

private theorem mul4 {a b : V} (h : a*4 = b*4) : a = b :=
  (mul_left_inj' (by exact_mod_cast (by decide : (4:Nat) ≠ 0))).mp h

theorem eqn_inj {a b c d : V} (h : Code.eqn a b = Code.eqn c d) : a = c ∧ b = d := by
  unfold Code.eqn at h; exact pair_ext_iff.mp (mul4 h)

theorem allQ_inj {a b c d : V} (h : Code.allQ a b = Code.allQ c d) : a = c ∧ b = d := by
  unfold Code.allQ at h; exact pair_ext_iff.mp (mul4 (add_right_cancel h))

theorem add_inj {a b c d : V} (h : Code.add a b = Code.add c d) : a = c ∧ b = d := by
  unfold Code.add at h; exact pair_ext_iff.mp (mul4 (add_right_cancel h))

theorem mul_inj {a b c d : V} (h : Code.mul a b = Code.mul c d) : a = c ∧ b = d := by
  unfold Code.mul at h; exact pair_ext_iff.mp (mul4 (add_right_cancel h))

theorem succ_inj {a b : V} (h : Code.succ a = Code.succ b) : a = b := by
  unfold Code.succ at h; exact mul4 (add_right_cancel h)

theorem exQ_inj {a b c d : V} (h : Code.exQ a b = Code.exQ c d) : a = c ∧ b = d := by
  unfold Code.exQ at h
  obtain ⟨e1, e2⟩ := allQ_inj (neg_inj h)
  exact ⟨e1, neg_inj e2⟩

theorem variableTerm_ne_zero (v : V) : variableTerm v ≠ 0 := by
  simp [variableTerm]

end free

end PropSnd.Hilbert

namespace PropSnd.Hilbert.Object
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object
open Code

open private eqGraph conjGraph allGraph instGraph valGraph presentation from PropSnd.Arithmetic.Theory

/-- Equality and PA in the language `L`. -/
def PAL : Theory L := 𝗘𝗤 + ((𝗣𝗔 : Theory ℒₒᵣ).lMap incl)

/-- Completeness for every theory containing `PAL`. -/
theorem proveInPA {Th : Theory L} (sub : PAL ⊆ Th) (σ : Sentence L)
    (result : ∀ (W : Type) [ORingStructure W] [W ⊧ₘ* 𝗣𝗔] (T : W → Prop),
      (expanded T).toStruc ⊧* Th → (expanded T).toStruc ⊧ σ) : Th ⊢ σ := by
  haveI : 𝗘𝗤 ⪯ Th := Entailment.WeakerThan.ofSubset (by
    intro x hx; exact sub (Or.inl hx))
  apply complete
  apply consequence_iff_consequence.{_,0}.mp
  apply consequence_iff_eq.mpr
  intro M ne m eq hTh
  let W := Structure.Model L M
  have mw : W ⊧ₘ* Th := Structure.ElementaryEquiv.modelsTheory.mp hTh
  apply (Structure.ElementaryEquiv.models (M₁ := M) (M₂ := W)).mpr
  obtain ⟨T, e⟩ := presentation (W := W)
  change (inferInstance : Structure L W).toStruc ⊧ σ
  change ((inferInstance : Structure L W).toStruc ⊧* Th) at mw
  rw [e] at mw ⊢
  letI expW := expanded T
  change W ⊧ₘ* Th at mw
  have mc : W ⊧ₘ* PAL := ModelsTheory.of_ss mw sub
  obtain ⟨_, pa⟩ := ModelsTheory.add_iff.mp mc
  haveI : W ⊧ₘ* 𝗣𝗔 := Theory.modelsTheory_onTheory₁.mp pa
  exact result W T mw

section models
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {T : V → Prop}

theorem read_atomClause (h : (expanded T).toStruc ⊧ atomClause) :
    ∀ l r : V, ClosedTerm l → ClosedTerm r → (T (eqn l r) ↔ value l = value r) := by
  letI expV := expanded T
  change V ⊧ₘ atomClause at h
  simp [models_iff, expV, atomClause, eqGraph, valGraph,
    (Program.impl (V := V) (Program.byCode valueStep .arg .zero)).spec.iff] at h
  intro l r hl hr
  exact h l r _ _ _ hl hr rfl rfl rfl

theorem read_negClause (h : (expanded T).toStruc ⊧ negClause) :
    ∀ f : V, Sent f → (T (Code.neg f) ↔ ¬ T f) := by
  letI expV := expanded T
  change V ⊧ₘ negClause at h
  simpa [models_iff, expV, negClause, (Program.impl (V := V) (Program.neg .arg)).spec.iff] using h

theorem read_conjClause (h : (expanded T).toStruc ⊧ conjClause) :
    ∀ f g : V, Sent f → Sent g → (T (Code.and f g) ↔ T f ∧ T g) := by
  letI expV := expanded T
  change V ⊧ₘ conjClause at h
  simp [models_iff, expV, conjClause, conjGraph] at h
  intro p q hp hq; exact h p q _ hp hq rfl

theorem read_boolean (hn : (expanded T).toStruc ⊧ negClause)
    (hc : (expanded T).toStruc ⊧ conjClause) : BooleanClauses T :=
  ⟨read_negClause hn, read_conjClause hc⟩

end models

end PropSnd.Hilbert.Object
