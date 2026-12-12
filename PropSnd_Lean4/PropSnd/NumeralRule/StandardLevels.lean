import PropSnd.Witness.FixedFormula

/-! # Finite applications of the numeral rule (paper IV, §§2–3)

`base(K,w)` is a fixed arithmetic formula in the two numerical parameters. The
construction is uniform in this formula so that the ordinary proof predicate
can later be connected to the chosen first-order proof coding. The terminal
implication is always tested by `base`, including at positive levels. The index
of `stage` is standard; all quantifiers in its interpretation range over the
whole PA model. -/

namespace PropSnd.NumeralRule
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness Code

/-- `m` has at most the designated variable 0 free. -/
def matrixTest : Semisentence ℒₒᵣ 1 :=
  “m. ∃ q, !(Program.allQ .zero .arg).graph q m ∧ !sentenceDef q”

def instanceGraph : Semisentence ℒₒᵣ 3 :=
  binaryApp (Program.replace .zero (.num (.snd .arg)) (.fst .arg))

def terminalGraph : Semisentence ℒₒᵣ 3 :=
  binaryApp (Program.imp (.allQ .zero (.fst .arg)) (.snd .arg))

/-- The arithmetical template at each fixed standard level. `K` is a number,
so it can code an internally finite extension of nonstandard length. -/
def stage (base : Semisentence ℒₒᵣ 2) : ℕ → Semisentence ℒₒᵣ 2
  | 0 => “k w. !sentenceDef w ∧ !base k w”
  | n+1 => stage base n ⋎ “k w. !sentenceDef w ∧ ∃ m, !matrixTest m ∧
      (∀ x, ∃ u, !instanceGraph u m x ∧ !(stage base n) k u) ∧
      ∃ v, !terminalGraph v m w ∧ !base k v”

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

omit [V ⊧ₘ* 𝗣𝗔] in
private theorem val_pairSlots {n : ℕ} (v : Fin n → V) (i j : Fin n) :
    (fun h => Semiterm.val (standardModel V) v Empty.elim
      (![ (#i : Semiterm ℒₒᵣ Empty n), #j] h)) = ![v i, v j] := by
  funext h
  match h with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

@[simp] theorem eval_matrixTest (v : Fin 1 → V) :
    Semiformula.Evalbm V v matrixTest ↔ Sent (allQ 0 (v 0)) := by
  simp [matrixTest, (Program.impl (V := V) (Program.allQ .zero .arg)).spec.iff, val_pairSlots]
  rfl

@[simp] theorem eval_instanceGraph (v : Fin 3 → V) :
    Semiformula.Evalbm V v instanceGraph ↔ v 0 = replace 0 (num (v 2)) (v 1) := by
  simp [instanceGraph]

@[simp] theorem eval_terminalGraph (v : Fin 3 → V) :
    Semiformula.Evalbm V v terminalGraph ↔ v 0 = imp (allQ 0 (v 1)) (v 2) := by
  simp [terminalGraph, Program.allQ, Program.tag, Code.allQ]

/-- The semantic recursion uses internal matrices and all internal numerals. -/
def Level (pr : V → V → Prop) : ℕ → V → V → Prop
  | 0, k, w => Sent w ∧ pr k w
  | n+1, k, w => Level pr n k w ∨ Sent w ∧ ∃ m, Sent (allQ 0 m) ∧
      (∀ x, Level pr n k (replace 0 (num x) m)) ∧ pr k (imp (allQ 0 m) w)

/-- Evaluation of the generated arithmetic formula, including its legality guards. -/
theorem eval_stage (base : Semisentence ℒₒᵣ 2) (n : ℕ) (k w : V) :
    Semiformula.Evalbm V ![k, w] (stage base n) ↔
      Level (fun k w => Semiformula.Evalbm V ![k,w] base) n k w := by
  induction n generalizing k w with
  | zero => simp [stage, Level, val_pairSlots]
  | succ n ih => simp [stage, Level, val_pairSlots, ih]

theorem level_mono (pr : V → V → Prop) {i j : ℕ} (h : i ≤ j) {k w : V} :
    Level pr i k w → Level pr j k w := by
  induction h with
  | refl => exact id
  | step _ ih => exact fun hx => Or.inl (ih hx)

/-- Standard-index, object-theoretic pairwise projection of §2, equation (low).
The assertion of the paper about an internal PR family of PA proofs is stronger. -/
def projectionSentence (base : Semisentence ℒₒᵣ 2) (i j : ℕ) : Sentence ℒₒᵣ :=
  “∀ k w, ¬!(stage base j) k w → ¬!(stage base i) k w”

theorem paProjection (base : Semisentence ℒₒᵣ 2) {i j : ℕ} (h : i ≤ j) :
    𝗣𝗔 ⊢ projectionSentence base i j := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁))
    (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M _ _
  simp [projectionSentence, models_iff, val_pairSlots, eval_stage]
  intro k w hj hi
  exact hj (level_mono _ h hi)

/-- Disquotation of the generated level at numerical parameters, for an arbitrary
compositional predicate on an arbitrary PA model. -/
theorem truth_stage {T : V → Prop} (cl : Clauses T) (base : Semisentence ℒₒᵣ 2)
    (n : ℕ) (k w : V) : T (qf 0 (fun i => num (![k,w] i)) (stage base n)) ↔
      Level (fun k w => Semiformula.Evalbm V ![k,w] base) n k w := by
  exact (truth_qf_num cl 0 (stage base n) _ (fun i => num_closed _)).trans
    (by simpa only [val_num] using eval_stage base n k w)

/-- Standard finite-level soundness follows from soundness of the *ordinary*
terminal proof predicate on sentence codes. The latter is the separate global
reflection input in §3. No induction on the truth predicate occurs inside PA. -/
theorem level_sound {T : V → Prop} (cl : Clauses T) (pr : V → V → Prop) (k : V)
    (ordinary : ∀ w, Sent w → pr k w → T w) (n : ℕ) (w : V) : Level pr n k w → T w := by
  induction n generalizing w with
  | zero => exact fun h => ordinary w h.1 h.2
  | succ n ih =>
    rintro (h | ⟨hw, m, hm, prem, term⟩)
    · exact ih w h
    · have hq := (cl.allQ 0 m hm).mpr (fun x => ih _ (prem x))
      exact (cl.toAtomBool.impl hm hw).mp (ordinary _ (sentImp _ _ hm hw) term) hq

theorem truth_stage_sound {T : V → Prop} (cl : Clauses T) (base : Semisentence ℒₒᵣ 2) (k : V)
    (ordinary : ∀ w, Sent w → Semiformula.Evalbm V ![k,w] base → T w)
    (n : ℕ) (w : V) : T (qf 0 (fun i => num (![k,w] i)) (stage base n)) → T w :=
  fun h => level_sound cl _ k ordinary n w ((truth_stage cl base n k w).mp h)

end PropSnd.NumeralRule
