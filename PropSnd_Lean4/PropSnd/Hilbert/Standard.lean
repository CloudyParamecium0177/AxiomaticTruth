import PropSnd.Hilbert.Object

/-!
# Round 2 (G8): the round-2 theories have a model on the standard numbers

This file is a non-vacuity check. It is imported by no file that proves a main
theorem. The main theorems (`Object.CTSnd_equiv_CT0`, `Object.CSnd_equiv_CInd`, …)
quantify over all models of PA and over arbitrary predicates `T`; nothing here
is used to prove them.

On `ℕ` (Foundation's standard model of PA, `models_Peano`), the predicate `StdT`
is the standard truth predicate for the project's sentence codes. It is defined
by recursion on a fuel bound for the connective depth (`Depth`, `Holds`), with
`Holds` reading equations by `value`. We prove:

* `stdT_clauses : Clauses StdT` and `stdT_typing`: the value, Boolean and numeral
  `∀` clauses (vacuous quantification included), and typing;
* `stdT_thetaInduction`: the `Θ`-instances of induction, by induction on `ℕ`;
  hence `stdT_sndH` (Hilbert `Snd`) by the reverse direction of round 2;
* `models_Cbase` … `models_CT0`: the expansion of `ℕ` by `StdT` satisfies each
  of the six round-2 object theories;
* `consistent_CTSnd`, `consistent_CT0`, `consistent_CSnd`, `consistent_CInd`:
  their consistency (Foundation's soundness theorem).

Using standard truth here does not conflict with the requirement that the truth
predicate is never defined as standard semantics: that requirement concerns the
proofs of the main theorems, which never mention `StdT`.
-/

namespace PropSnd.Hilbert.Standard
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object
open Code

/-! ### Shapes of formula codes, in every model of PA -/

section shapes
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem mod_eqn (t u : V) : eqn t u % 4 = 0 := by
  have ep : eqn t u = ⟪t,u⟫*4+(0:V) := by simp [eqn]
  rw [ep]; simp

theorem mod_neg (p : V) : Code.neg p % 4 = 1 := by
  have ep : Code.neg p = p*4+(1:V) := rfl
  rw [ep]; simp

theorem mod_and (p q : V) : Code.and p q % 4 = 2 := by
  have ep : Code.and p q = ⟪p,q⟫*4+(2:V) := rfl
  rw [ep]; simpa using tag_mod ⟪p,q⟫ 2 (by decide)

theorem mod_allQ (v p : V) : allQ v p % 4 = 3 := by
  have ep : allQ v p = ⟪v,p⟫*4+(3:V) := rfl
  rw [ep]; simpa using tag_mod ⟪v,p⟫ 3 (by decide)

private theorem ne01 : (0:V) ≠ 1 := by exact_mod_cast (by decide : (0:Nat) ≠ 1)
private theorem ne02 : (0:V) ≠ 2 := by exact_mod_cast (by decide : (0:Nat) ≠ 2)
private theorem ne03 : (0:V) ≠ 3 := by exact_mod_cast (by decide : (0:Nat) ≠ 3)
private theorem ne12 : (1:V) ≠ 2 := by exact_mod_cast (by decide : (1:Nat) ≠ 2)
private theorem ne13 : (1:V) ≠ 3 := by exact_mod_cast (by decide : (1:Nat) ≠ 3)
private theorem ne23 : (2:V) ≠ 3 := by exact_mod_cast (by decide : (2:Nat) ≠ 3)

theorem eqn_ne_neg (t u p : V) : eqn t u ≠ Code.neg p := fun h => by
  have h' : eqn t u % 4 = Code.neg p % 4 := by rw [h]
  rw [mod_eqn, mod_neg] at h'; exact ne01 h'
theorem eqn_ne_and (t u p q : V) : eqn t u ≠ Code.and p q := fun h => by
  have h' : eqn t u % 4 = Code.and p q % 4 := by rw [h]
  rw [mod_eqn, mod_and] at h'; exact ne02 h'
theorem eqn_ne_allQ (t u v p : V) : eqn t u ≠ allQ v p := fun h => by
  have h' : eqn t u % 4 = allQ v p % 4 := by rw [h]
  rw [mod_eqn, mod_allQ] at h'; exact ne03 h'
theorem neg_ne_and (p q r : V) : Code.neg p ≠ Code.and q r := fun h => by
  have h' : Code.neg p % 4 = Code.and q r % 4 := by rw [h]
  rw [mod_neg, mod_and] at h'; exact ne12 h'
theorem neg_ne_allQ (p v q : V) : Code.neg p ≠ allQ v q := fun h => by
  have h' : Code.neg p % 4 = allQ v q % 4 := by rw [h]
  rw [mod_neg, mod_allQ] at h'; exact ne13 h'
theorem and_ne_allQ (p q v r : V) : Code.and p q ≠ allQ v r := fun h => by
  have h' : Code.and p q % 4 = allQ v r % 4 := by rw [h]
  rw [mod_and, mod_allQ] at h'; exact ne23 h'

theorem eqn_inj {t u t' u' : V} (h : eqn t u = eqn t' u') : t = t' ∧ u = u' := by
  unfold eqn at h
  exact pair_ext_iff.mp ((mul_left_inj' (by exact_mod_cast (by decide : (4:Nat) ≠ 0))).mp h)

theorem allQ_inj {v p v' p' : V} (h : allQ v p = allQ v' p') : v = v' ∧ p = p' := by
  unfold allQ at h
  exact pair_ext_iff.mp ((mul_left_inj' (by exact_mod_cast (by decide : (4:Nat) ≠ 0))).mp
    (add_right_cancel h))

theorem lt_neg (p : V) : p < Code.neg p := by
  simpa [Code.neg] using tag_lt p 1 (by decide)
theorem lt_and_left (p q : V) : p < Code.and p q :=
  (le_pair_left _ _).trans_lt (by simpa [Code.and] using tag_lt ⟪p,q⟫ 2 (by decide))
theorem lt_and_right (p q : V) : q < Code.and p q :=
  (le_pair_right _ _).trans_lt (by simpa [Code.and] using tag_lt ⟪p,q⟫ 2 (by decide))
theorem lt_allQ (v p : V) : p < allQ v p :=
  (le_pair_right _ _).trans_lt (by simpa [allQ] using tag_lt ⟪v,p⟫ 3 (by decide))

theorem sent_eqn {l r : V} (hl : ClosedTerm l) (hr : ClosedTerm r) : Sent (eqn l r) := by
  intro x s; simp [hl x s, hr x s]

end shapes

/-! ### Standard truth on `ℕ` -/

section standard

/-- `Depth k f`: the code `f` has at most `k` nested connectives. Every number is a
formula code (`formulaCases`), and every code has a depth bound (`depth_exists`). -/
def Depth : ℕ → ℕ → Prop
  | 0, f => ∃ t u : ℕ, f = eqn t u
  | k+1, f => (∃ t u : ℕ, f = eqn t u) ∨ (∃ p, f = Code.neg p ∧ Depth k p) ∨
      (∃ p q, f = Code.and p q ∧ Depth k p ∧ Depth k q) ∨ (∃ v p, f = allQ v p ∧ Depth k p)

/-- Truth with fuel `k`: equations by `value`, `¬`, `∧`, and `∀` over numeral
instances. With fuel above the depth the value no longer depends on the fuel
(`holds_stable`). -/
def Holds : ℕ → ℕ → Prop
  | 0, _ => False
  | k+1, f => (∃ t u : ℕ, f = eqn t u ∧ value t = value u) ∨
      (∃ p, f = Code.neg p ∧ ¬ Holds k p) ∨
      (∃ p q, f = Code.and p q ∧ Holds k p ∧ Holds k q) ∨
      (∃ v p, f = allQ v p ∧ ∀ a : ℕ, Holds k (replace v (num a) p))

theorem holds_eqn (k t u : ℕ) : Holds (k+1) (eqn t u) ↔ value t = value u := by
  simp only [Holds]
  constructor
  · rintro (⟨t', u', e, h⟩ | ⟨p, e, -⟩ | ⟨p, q, e, -⟩ | ⟨v, p, e, -⟩)
    · obtain ⟨rfl, rfl⟩ := eqn_inj e; exact h
    · exact absurd e (eqn_ne_neg _ _ _)
    · exact absurd e (eqn_ne_and _ _ _ _)
    · exact absurd e (eqn_ne_allQ _ _ _ _)
  · intro h; exact Or.inl ⟨t, u, rfl, h⟩

theorem holds_neg (k p : ℕ) : Holds (k+1) (Code.neg p) ↔ ¬ Holds k p := by
  simp only [Holds]
  constructor
  · rintro (⟨t, u, e, -⟩ | ⟨p', e, h⟩ | ⟨q, r, e, -⟩ | ⟨v, q, e, -⟩)
    · exact absurd e.symm (eqn_ne_neg _ _ _)
    · rw [PropSnd.Hilbert.neg_inj e]; exact h
    · exact absurd e (neg_ne_and _ _ _)
    · exact absurd e (neg_ne_allQ _ _ _)
  · intro h; exact Or.inr (Or.inl ⟨p, rfl, h⟩)

theorem holds_and (k p q : ℕ) : Holds (k+1) (Code.and p q) ↔ Holds k p ∧ Holds k q := by
  simp only [Holds]
  constructor
  · rintro (⟨t, u, e, -⟩ | ⟨r, e, -⟩ | ⟨p', q', e, h⟩ | ⟨v, r, e, -⟩)
    · exact absurd e.symm (eqn_ne_and _ _ _ _)
    · exact absurd e.symm (neg_ne_and _ _ _)
    · obtain ⟨rfl, rfl⟩ := PropSnd.Hilbert.and_inj e; exact h
    · exact absurd e (and_ne_allQ _ _ _ _)
  · intro h; exact Or.inr (Or.inr (Or.inl ⟨p, q, rfl, h⟩))

theorem holds_allQ (k v p : ℕ) :
    Holds (k+1) (allQ v p) ↔ ∀ a : ℕ, Holds k (replace v (num a) p) := by
  simp only [Holds]
  constructor
  · rintro (⟨t, u, e, -⟩ | ⟨r, e, -⟩ | ⟨q, r, e, -⟩ | ⟨v', p', e, h⟩)
    · exact absurd e.symm (eqn_ne_allQ _ _ _ _)
    · exact absurd e.symm (neg_ne_allQ _ _ _)
    · exact absurd e.symm (and_ne_allQ _ _ _ _)
    · obtain ⟨rfl, rfl⟩ := allQ_inj e; exact h
  · intro h; exact Or.inr (Or.inr (Or.inr ⟨v, p, rfl, h⟩))

theorem depth_eqn (k t u : ℕ) : Depth k (eqn t u) := by
  cases k with
  | zero => exact ⟨t, u, rfl⟩
  | succ k => exact Or.inl ⟨t, u, rfl⟩

theorem depth_neg (k p : ℕ) : Depth (k+1) (Code.neg p) ↔ Depth k p := by
  simp only [Depth]
  constructor
  · rintro (⟨t, u, e⟩ | ⟨p', e, h⟩ | ⟨q, r, e, -⟩ | ⟨v, q, e, -⟩)
    · exact absurd e.symm (eqn_ne_neg _ _ _)
    · rw [PropSnd.Hilbert.neg_inj e]; exact h
    · exact absurd e (neg_ne_and _ _ _)
    · exact absurd e (neg_ne_allQ _ _ _)
  · intro h; exact Or.inr (Or.inl ⟨p, rfl, h⟩)

theorem depth_and (k p q : ℕ) : Depth (k+1) (Code.and p q) ↔ Depth k p ∧ Depth k q := by
  simp only [Depth]
  constructor
  · rintro (⟨t, u, e⟩ | ⟨r, e, -⟩ | ⟨p', q', e, h⟩ | ⟨v, r, e, -⟩)
    · exact absurd e.symm (eqn_ne_and _ _ _ _)
    · exact absurd e.symm (neg_ne_and _ _ _)
    · obtain ⟨rfl, rfl⟩ := PropSnd.Hilbert.and_inj e; exact h
    · exact absurd e (and_ne_allQ _ _ _ _)
  · intro h; exact Or.inr (Or.inr (Or.inl ⟨p, q, rfl, h⟩))

theorem depth_allQ (k v p : ℕ) : Depth (k+1) (allQ v p) ↔ Depth k p := by
  simp only [Depth]
  constructor
  · rintro (⟨t, u, e⟩ | ⟨r, e, -⟩ | ⟨q, r, e, -⟩ | ⟨v', p', e, h⟩)
    · exact absurd e.symm (eqn_ne_allQ _ _ _ _)
    · exact absurd e.symm (neg_ne_allQ _ _ _)
    · exact absurd e.symm (and_ne_allQ _ _ _ _)
    · obtain ⟨rfl, rfl⟩ := allQ_inj e; exact h
  · intro h; exact Or.inr (Or.inr (Or.inr ⟨v, p, rfl, h⟩))

theorem depth_succ : ∀ {k f : ℕ}, Depth k f → Depth (k+1) f
  | 0, _, h => Or.inl h
  | k+1, _, h => by
    rcases h with ⟨t, u, e⟩ | ⟨p, e, h⟩ | ⟨p, q, e, hp, hq⟩ | ⟨v, p, e, h⟩
    · exact Or.inl ⟨t, u, e⟩
    · exact Or.inr (Or.inl ⟨p, e, depth_succ h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨p, q, e, depth_succ hp, depth_succ hq⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨v, p, e, depth_succ h⟩))

theorem depth_mono {k j f : ℕ} (h : Depth k f) (hkj : k ≤ j) : Depth j f := by
  induction hkj with
  | refl => exact h
  | step _ ih => exact depth_succ ih

theorem depth_exists (f : ℕ) : ∃ k, Depth k f := by
  refine Nat.strong_induction_on f ?_
  intro f ih
  rcases formulaCases f with ⟨t, u, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨v, p, rfl⟩
  · exact ⟨0, depth_eqn 0 t u⟩
  · obtain ⟨k, hk⟩ := ih p (lt_neg p)
    exact ⟨k+1, (depth_neg k p).mpr hk⟩
  · obtain ⟨k, hk⟩ := ih p (lt_and_left p q)
    obtain ⟨j, hj⟩ := ih q (lt_and_right p q)
    exact ⟨max k j + 1, (depth_and _ p q).mpr
      ⟨depth_mono hk (le_max_left _ _), depth_mono hj (le_max_right _ _)⟩⟩
  · obtain ⟨k, hk⟩ := ih p (lt_allQ v p)
    exact ⟨k+1, (depth_allQ k v p).mpr hk⟩

/-- Substitution does not change the depth bound. -/
theorem depth_replace : ∀ {k f : ℕ} (x r : ℕ), Depth k f → Depth k (replace x r f)
  | 0, _, x, r, ⟨t, u, e⟩ => by rw [e, Code.sub_eqn]; exact depth_eqn _ _ _
  | k+1, _, x, r, h => by
    rcases h with ⟨t, u, rfl⟩ | ⟨p, rfl, h⟩ | ⟨p, q, rfl, hp, hq⟩ | ⟨v, p, rfl, h⟩
    · rw [Code.sub_eqn]; exact depth_eqn _ _ _
    · rw [Code.sub_neg]; exact (depth_neg k _).mpr (depth_replace x r h)
    · rw [Code.sub_and]; exact (depth_and k _ _).mpr ⟨depth_replace x r hp, depth_replace x r hq⟩
    · rw [Code.sub_allQ]
      split
      · exact (depth_allQ k v p).mpr h
      · exact (depth_allQ k v _).mpr (depth_replace x r h)

/-- Above a depth bound, the fuel does not matter. -/
theorem holds_stable : ∀ {k f : ℕ}, Depth k f → ∀ j, k ≤ j → (Holds (j+1) f ↔ Holds (k+1) f)
  | 0, _, ⟨t, u, e⟩, j, _ => by rw [e, holds_eqn, holds_eqn]
  | k+1, _, h, j, hkj => by
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hkj' : k ≤ j := by omega
    rcases h with ⟨t, u, rfl⟩ | ⟨p, rfl, h⟩ | ⟨p, q, rfl, hp, hq⟩ | ⟨v, p, rfl, h⟩
    · rw [holds_eqn, holds_eqn]
    · rw [holds_neg, holds_neg, holds_stable h j hkj']
    · rw [holds_and, holds_and, holds_stable hp j hkj', holds_stable hq j hkj']
    · rw [holds_allQ, holds_allQ]
      exact forall_congr' fun a => holds_stable (depth_replace v (num a) h) j hkj'

theorem holds_agree {k j f : ℕ} (hk : Depth k f) (hj : Depth j f) :
    Holds (k+1) f ↔ Holds (j+1) f :=
  (holds_stable hk (max k j) (le_max_left _ _)).symm.trans
    (holds_stable hj (max k j) (le_max_right _ _))

/-- The standard truth predicate for the project's sentence codes. -/
def StdT (f : ℕ) : Prop := Sent f ∧ ∃ k, Depth k f ∧ Holds (k+1) f

theorem stdT_iff {k f : ℕ} (hk : Depth k f) : StdT f ↔ Sent f ∧ Holds (k+1) f := by
  constructor
  · rintro ⟨s, j, hj, h⟩; exact ⟨s, (holds_agree hk hj).mpr h⟩
  · rintro ⟨s, h⟩; exact ⟨s, k, hk, h⟩

/-- `StdT` satisfies the clauses of `C`: the value clause, the Boolean clauses and
the numeral clause for `∀` (vacuous quantification included). -/
theorem stdT_clauses : Clauses StdT where
  atom l r hl hr := by
    rw [stdT_iff (depth_eqn 0 l r), holds_eqn]
    exact and_iff_right (sent_eqn hl hr)
  neg f hf := by
    obtain ⟨k, hk⟩ := depth_exists f
    rw [stdT_iff ((depth_neg k f).mpr hk), stdT_iff hk, holds_neg]
    simp [Code.sentNeg f hf, hf]
  and f g hf hg := by
    obtain ⟨k, hk⟩ := depth_exists f
    obtain ⟨j, hj⟩ := depth_exists g
    have hk' := depth_mono hk (le_max_left k j)
    have hj' := depth_mono hj (le_max_right k j)
    rw [stdT_iff ((depth_and _ f g).mpr ⟨hk', hj'⟩), stdT_iff hk', stdT_iff hj', holds_and]
    simp [Code.sentAnd f g hf hg, hf, hg]
  allQ v f hs := by
    obtain ⟨k, hk⟩ := depth_exists f
    rw [stdT_iff ((depth_allQ k v f).mpr hk), holds_allQ]
    refine ⟨fun h a => ?_, fun h => ⟨hs, fun a => ?_⟩⟩
    · exact (stdT_iff (depth_replace v (num a) hk)).mpr ⟨sentInstance hs a, h.2 a⟩
    · exact ((stdT_iff (depth_replace v (num a) hk)).mp (h a)).2

/-- Typing holds by construction. -/
theorem stdT_typing : ∀ e, StdT e → Sent e := fun _ h => h.1

/-- The `Θ`-instances of induction hold on `ℕ` for every predicate. -/
theorem stdT_thetaInduction : ThetaInduction StdT := by
  intro c d m B h0 hs k
  induction k with
  | zero => exact h0
  | succ n ih => exact hs n ih

/-- Hilbert `Snd` for `StdT`, from the reverse direction of round 2. -/
theorem stdT_sndH : SndH StdT := (propRefH_of_induction stdT_clauses stdT_thetaInduction).sndH

end standard

/-! ### The expanded standard model satisfies the round-2 theories -/

section objectLevel

open private eqGraph conjGraph allGraph instGraph valGraph from PropSnd.Arithmetic.Theory

/-- The converse of `Object.extractClauses`: a predicate with the clauses makes the
expansion satisfy `clauseSentence`. -/
theorem satisfies_clauseSentence {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {T : V → Prop}
    (cl : Clauses T) : (expanded T).toStruc ⊧ Object.clauseSentence := by
  letI expV := expanded T
  change (V ⊧ₘ atomClause) ∧ (V ⊧ₘ negClause) ∧ (V ⊧ₘ conjClause) ∧ (V ⊧ₘ quantClause)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [models_iff, expV, atomClause, eqGraph, valGraph,
      (Program.impl (V := V) (Program.byCode valueStep .arg .zero)).spec.iff]
    intro l r f x y hl hr ef ex ey
    subst ef ex ey
    exact cl.atom l r hl hr
  · simp [models_iff, expV, negClause, (Program.impl (V := V) (Program.neg .arg)).spec.iff]
    exact cl.neg
  · simp [models_iff, expV, conjClause, conjGraph]
    intro p q f hp hq ef
    subst ef
    exact cl.and p q hp hq
  · simp [models_iff, expV, quantClause, allGraph, instGraph, Program.allQ, Program.tag]
    exact cl.allQ

private theorem models_singleton {σ : Sentence L} (h : (expanded StdT).toStruc ⊧ σ) :
    (expanded StdT).toStruc ⊧* ({σ} : Theory L) := by
  letI := expanded StdT
  change ℕ ⊧ₘ* ({σ} : Theory L)
  exact modelsTheory_iff.mpr fun hτ => by rw [Set.mem_singleton_iff.mp hτ]; exact h

/-- `(ℕ, StdT)` is a model of `C`: equality, PA in the language `L`, and the clauses. -/
theorem models_Cbase : (expanded StdT).toStruc ⊧* Object.Cbase := by
  letI expN := expanded StdT
  haveI : Structure.Eq L ℕ := ⟨fun _ _ => Iff.rfl⟩
  change ℕ ⊧ₘ* Object.Cbase
  refine ModelsTheory.add_iff.mpr ⟨ModelsTheory.add_iff.mpr ⟨inferInstance, ?_⟩, ?_⟩
  · exact Theory.modelsTheory_onTheory₁.mpr (inferInstanceAs (ℕ ⊧ₘ* 𝗣𝗔))
  · exact models_singleton (satisfies_clauseSentence stdT_clauses)

/-- `(ℕ, StdT)` is a model of `CT⁻_un`. -/
theorem models_CTminus : (expanded StdT).toStruc ⊧* Object.CTminus := by
  letI expN := expanded StdT
  change ℕ ⊧ₘ* Object.CTminus
  exact ModelsTheory.add_iff.mpr
    ⟨models_Cbase, models_singleton ((Object.models_typing StdT).mpr stdT_typing)⟩

/-- `(ℕ, StdT)` is a model of `C + Snd` (Hilbert). -/
theorem models_CSnd : (expanded StdT).toStruc ⊧* Object.CSnd := by
  letI expN := expanded StdT
  change ℕ ⊧ₘ* Object.CSnd
  exact ModelsTheory.add_iff.mpr
    ⟨models_Cbase, models_singleton ((Object.models_sndH StdT).mpr stdT_sndH)⟩

/-- `(ℕ, StdT)` is a model of `CT⁻_un + Snd` (Hilbert). -/
theorem models_CTSnd : (expanded StdT).toStruc ⊧* Object.CTSnd := by
  letI expN := expanded StdT
  change ℕ ⊧ₘ* Object.CTSnd
  exact ModelsTheory.add_iff.mpr
    ⟨models_CTminus, models_singleton ((Object.models_sndH StdT).mpr stdT_sndH)⟩

/-- `(ℕ, StdT)` is a model of `C + IΔ₀(T_s)`. -/
theorem models_CInd : (expanded StdT).toStruc ⊧* Object.CInd := by
  letI expN := expanded StdT
  change ℕ ⊧ₘ* Object.CInd
  refine ModelsTheory.add_iff.mpr ⟨models_Cbase, modelsTheory_iff.mpr fun hσ => ?_⟩
  obtain ⟨⟨k, p⟩, rfl⟩ := hσ
  exact Object.satisfies_inductionSentence stdT_clauses stdT_sndH p

/-- `(ℕ, StdT)` is a model of `CT_{0,un} = CT⁻_un + IΔ₀(T)`. -/
theorem models_CT0 : (expanded StdT).toStruc ⊧* Object.CT0 := by
  letI expN := expanded StdT
  change ℕ ⊧ₘ* Object.CT0
  refine ModelsTheory.add_iff.mpr ⟨models_CTminus, modelsTheory_iff.mpr fun hσ => ?_⟩
  obtain ⟨⟨k, p⟩, rfl⟩ := hσ
  exact Object.satisfies_inductionSentenceRaw stdT_clauses stdT_typing stdT_sndH p

/-! Consistency, by Foundation's soundness theorem. -/

theorem consistent_CTSnd : Entailment.Consistent Object.CTSnd :=
  consistent_of_satidfiable ⟨_, models_CTSnd⟩
theorem consistent_CT0 : Entailment.Consistent Object.CT0 :=
  consistent_of_satidfiable ⟨_, models_CT0⟩
theorem consistent_CSnd : Entailment.Consistent Object.CSnd :=
  consistent_of_satidfiable ⟨_, models_CSnd⟩
theorem consistent_CInd : Entailment.Consistent Object.CInd :=
  consistent_of_satidfiable ⟨_, models_CInd⟩

end objectLevel

end PropSnd.Hilbert.Standard
