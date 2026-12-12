import PropSnd.Arithmetic.Theory

/-! # Bounded external predicates on a model of PA
Arithmetic comprehension below an internal bound and the fibre diagonal
from the bounded-predicate lemma of *Definable Elements and Uniform Truth*.
-/
namespace PropSnd.Definability
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object

variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

/-- Comprehension for any arithmetically definable predicate with parameters.
The bounded word is unique. -/
theorem arithmeticWord (P : M → Prop) [Language.DefinablePred ℒₒᵣ P] (b : M) :
    ∃! w : M, w < Exp.exp b ∧ ∀ i < b, i ∈ w ↔ P i := by
  suffices h : ∀ d : M, ∃ w : M, (∀ i, i ∈ w ↔ i < d ∧ P i) by
    obtain ⟨w, hw⟩ := h b
    refine ⟨w, ⟨lt_exp_iff.mpr (fun i hi => ((hw i).mp hi).1),
      fun i hi => by simp [hw, hi]⟩, ?_⟩
    rintro v ⟨hv, hv'⟩
    apply mem_ext
    intro i
    by_cases hi : i < b
    · simp [hv' i hi, hw, hi]
    · have hmem : i ∉ v := fun h => hi (lt_exp_iff.mp hv _ h)
      simp [hw, hi, hmem]
  intro d
  induction d using paInd
  · definability
  case z => exact ⟨0, by simp⟩
  case step d ih =>
    obtain ⟨w, hw⟩ := ih
    by_cases hd : P d
    · refine ⟨insert d w, fun i => ?_⟩
      rw [mem_bitInsert_iff, hw, lt_succ_iff_le, le_iff_eq_or_lt]
      by_cases h : i = d <;> simp [h, hd]
    · refine ⟨w, fun i => ?_⟩
      rw [hw, lt_succ_iff_le, le_iff_eq_or_lt]
      by_cases h : i = d <;> simp [h, hd]

/-- Some fibre of every bounded arithmetic function contains two words
which differ at the bit selected by this fibre. Both words have length at most B. -/
theorem oppositeBits {f : M → M} [Language.DefinableFunction₁ ℒₒᵣ f]
    (B : M) (bound : ∀ x < Exp.exp B, f x < B) :
    ∃ x < Exp.exp B, ∃ y < Exp.exp B, f x = f y ∧ f x ∈ x ∧ f x ∉ y := by
  let P := fun i : M => ∃ y < Exp.exp B, f y = i ∧ i ∉ y
  haveI : Language.DefinablePred ℒₒᵣ P := by unfold P; definability
  obtain ⟨x, ⟨hx, h⟩, _⟩ := arithmeticWord P B
  have bit := h (f x) (bound x hx)
  have yes : f x ∈ x := by
    by_contra hn
    exact hn (bit.mpr ⟨x, hx, rfl, hn⟩)
  obtain ⟨y, hy, eqn, no⟩ := bit.mp yes
  exact ⟨x, hx, y, hy, eqn.symm, yes, no⟩

/-- Recognizing a subset of an externally specified bounded range need not
itself be arithmetically definable. -/
def Factors (P : M → Prop) : Prop :=
  ∃ (B : M) (f : M → M), Language.DefinableFunction₁ ℒₒᵣ f ∧
    (∀ x, f x < B) ∧ ∃ U : M → Prop, ∀ x, P x ↔ U (f x)

namespace Factors
variable {P Q : M → Prop}

omit [M ⊧ₘ* 𝗣𝗔] in
lemma congr (h : Factors P) (e : ∀ x, P x ↔ Q x) : Factors Q := by
  obtain ⟨B, f, df, hb, U, h⟩ := h
  exact ⟨B, f, df, hb, U, fun x => (e x).symm.trans (h x)⟩

omit [M ⊧ₘ* 𝗣𝗔] in
lemma not (h : Factors P) : Factors (fun x => ¬P x) := by
  obtain ⟨B, f, df, hb, U, h⟩ := h
  exact ⟨B, f, df, hb, fun i => ¬U i, fun x => (h x).not⟩

lemma and (h : Factors P) (h' : Factors Q) : Factors (fun x => P x ∧ Q x) := by
  obtain ⟨B, f, df, hb, U, h⟩ := h
  obtain ⟨C, g, dg, hc, W, h'⟩ := h'
  exact ⟨⟪B,C⟫, fun x => ⟪f x, g x⟫, by definability,
    fun x => pair_lt_pair (hb x) (hc x), fun i => U (π₁ i) ∧ W (π₂ i),
    fun x => by simp [h x, h' x]⟩

lemma or (h : Factors P) (h' : Factors Q) : Factors (fun x => P x ∨ Q x) :=
  ((h.not.and h'.not).not).congr (fun _ => by tauto)

lemma arithmetic (P : M → Prop) [Language.DefinablePred ℒₒᵣ P] : Factors P := by
  classical
  refine ⟨2, (fun x => if P x then 1 else 0), ?_, (fun x => ?_), (· = 1), fun x => ?_⟩
  · change Language.Definable ℒₒᵣ (fun v : Fin 2 → M => v 0 = if P (v 1) then 1 else 0)
    apply Language.Definable.of_iff (Q := fun v => (P (v 1) ∧ v 0 = 1) ∨ (¬P (v 1) ∧ v 0 = 0))
    · definability
    · intro v; by_cases h : P (v 1) <;> simp [h]
  · by_cases h : P x <;> simp [h, show (1 : M) < 2 from by exact_mod_cast (by decide : (1 : ℕ) < 2)]
  · by_cases h : P x <;> simp [h]


lemma boundedAtom {A : M → Prop} {c : M} (bound : ∀ x, A x → x < c)
    (t : M → M) [Language.DefinableFunction₁ ℒₒᵣ t] : Factors (fun x => A (t x)) := by
  classical
  refine ⟨c+1, fun x => min (t x) c, ?_, fun x => lt_succ_iff_le.mpr (min_le_right _ _),
    A, fun x => ?_⟩
  · change Language.Definable ℒₒᵣ (fun v : Fin 2 → M => v 0 = min (t (v 1)) c)
    apply Language.Definable.of_iff (Q := fun v => (t (v 1) ≤ c ∧ v 0 = t (v 1)) ∨
        (c ≤ t (v 1) ∧ v 0 = c))
    · definability
    · intro v; rcases lt_trichotomy (t (v 1)) c with h | h | h
      · simp [h.le, not_le.mpr h]
      · simp [h]
      · simp [h.le, not_le.mpr h]
  · change A (t x) ↔ A (min (t x) c)
    by_cases h : t x < c
    · simp [min_eq_left h.le]
    · rw [min_eq_right (le_of_not_gt h)]
      exact iff_of_false (fun ha => h (bound _ ha)) (fun ha => (_root_.lt_irrefl c) (bound _ ha))

private theorem wordGraph (B C : M) (R : M → M → Prop) [Language.DefinableRel ℒₒᵣ R] :
    Language.Definable ℒₒᵣ (fun v : Fin 2 → M =>
      v 0 < C ∧ ∀ i < B, i ∈ v 0 ↔ R (v 1) i) := by
  definability

/-- A quantifier reads the set of attained child values. Its code is formed
using the arithmetic graph of the child function only. -/
lemma ex (h : Factors P) : Factors (fun e : M => ∃ y, P (adjoin y e)) := by
  classical
  obtain ⟨B, f, df, hb, U, h⟩ := h
  let R (e i : M) := ∃ y, f (adjoin y e) = i
  have dR (e : M) : Language.DefinablePred ℒₒᵣ (R e) := by unfold R; definability
  haveI dR₂ : Language.DefinableRel ℒₒᵣ R := by unfold R; definability
  let g (e : M) := (arithmeticWord (R e) B).choose
  have spec (e : M) := (arithmeticWord (R e) B).choose_spec
  have dg : Language.DefinableFunction₁ ℒₒᵣ g := by
    apply Language.Definable.of_iff (Q := fun v : Fin 2 → M =>
      v 0 < Exp.exp B ∧ ∀ i < B, i ∈ v 0 ↔ R (v 1) i)
    · exact wordGraph B _ R
    · intro v
      constructor
      · intro eqn; rw [eqn]; exact (spec _).1
      · exact (spec _).2 _
  refine ⟨Exp.exp B, g, dg, fun e => (spec e).1.1, fun w => ∃ i < B, i ∈ w ∧ U i, ?_⟩
  intro e
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨f (adjoin y e), hb _, ((spec e).1.2 _ (hb _)).mpr ⟨y, rfl⟩, (h _).mp hy⟩
  · rintro ⟨i, hi, hg, hu⟩
    obtain ⟨y, rfl⟩ := ((spec e).1.2 i hi).mp hg
    exact ⟨y, (h _).mpr hu⟩

lemma all (h : Factors P) : Factors (fun e : M => ∀ y, P (adjoin y e)) :=
  h.not.ex.not.congr (fun _ => by simp)

end Factors

private noncomputable def env (e : M) (i : Fin n) : M := nth e (i.val : M)

private theorem env_cons (x e : M) : env (n := n+1) (adjoin x e) = x :> env e := by
  funext i; cases i using Fin.cases <;> simp [env, Nat.cast_succ]

private noncomputable def term (A : M → Prop) (t : Semiterm L Empty n) (e : M) :=
  Semiterm.val (expanded A) (env e) Empty.elim t

private theorem term_def (A : M → Prop) (t : Semiterm L Empty n) :
    Language.DefinableFunction₁ ℒₒᵣ (term A t) := by
  induction t with
  | bvar i => change Language.DefinableFunction₁ ℒₒᵣ (fun e => nth e (i.val : M)); definability
  | fvar x => exact x.elim
  | func f v ih =>
    cases f with
    | zero => change Language.DefinableFunction₁ ℒₒᵣ (fun _ : M => (0 : M)); definability
    | one => change Language.DefinableFunction₁ ℒₒᵣ (fun _ : M => (1 : M)); definability
    | add =>
      change Language.DefinableFunction₁ ℒₒᵣ (fun e => term A (v 0) e + term A (v 1) e)
      haveI := ih 0; haveI := ih 1; definability
    | mul =>
      change Language.DefinableFunction₁ ℒₒᵣ (fun e => term A (v 0) e * term A (v 1) e)
      haveI := ih 0; haveI := ih 1; definability

private theorem rel_factors {A : M → Prop} {c : M} (bound : ∀ x, A x → x < c)
    (r : L.Rel k) (ts : Fin k → Semiterm L Empty n) :
    Factors (fun e => Semiformula.Eval (expanded A) (env e) Empty.elim (.rel r ts)) := by
  cases r with
  | inr r => cases r; haveI := term_def A (ts 0); exact Factors.boundedAtom bound (term A (ts 0))
  | inl r =>
    cases r with
    | eq =>
      change Factors (fun e => term A (ts 0) e = term A (ts 1) e)
      haveI := term_def A (ts 0); haveI := term_def A (ts 1)
      exact @Factors.arithmetic M _ _ _ (by definability)
    | lt =>
      change Factors (fun e => term A (ts 0) e < term A (ts 1) e)
      haveI := term_def A (ts 0); haveI := term_def A (ts 1)
      exact @Factors.arithmetic M _ _ _ (by definability)

/-- Bounded factorization for each standard formula of arithmetic with one
externally interpreted bounded predicate. The arguments range over all internal
assignments, with no coding hypothesis on the external predicate. -/
theorem boundedFactor {A : M → Prop} {c : M} (bound : ∀ x, A x → x < c)
    (θ : Semisentence L n) :
    Factors (fun e => Semiformula.Eval (expanded A) (fun i => nth e (i.val : M)) Empty.elim θ) := by
  change Factors (fun e => Semiformula.Eval (expanded A) (env e) Empty.elim θ)
  induction θ with
  | verum => exact Factors.arithmetic (fun _ : M => True)
  | falsum => exact Factors.arithmetic (fun _ : M => False)
  | rel r ts => exact rel_factors bound r ts
  | nrel r ts => exact (rel_factors bound r ts).not
  | and p q hp hq => exact hp.and hq
  | or p q hp hq => exact hp.or hq
  | ex p hp => exact hp.ex.congr (fun e => by change (∃ y, _) ↔ ∃ y, Semiformula.Eval (expanded A) (y :> env e) Empty.elim p; simp only [env_cons])
  | all p hp => exact hp.all.congr (fun e => by change (∀ y, _) ↔ ∀ y, Semiformula.Eval (expanded A) (y :> env e) Empty.elim p; simp only [env_cons])

end PropSnd.Definability
