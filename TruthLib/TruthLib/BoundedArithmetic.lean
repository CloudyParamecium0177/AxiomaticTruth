import TruthLib.Arithmetic.LocalCoding.Definable

/-! Bounded external predicates on arbitrary PA models. Only arithmetic relations
enter the bounded comprehension used to handle an unbounded quantifier. -/
namespace TruthLib.DefinableElements

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private instance (priority := low) ofSigma {n : ℕ} {R : (Fin n → M) → Prop}
    [h : 𝚺ᴬ₁.Definable R] : Language.Definable ℒₒᵣ R := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.val, hφ⟩

theorem arithmeticWord (P : M → Prop) [hp : Language.DefinablePred ℒₒᵣ P] (b : M) :
    ∃! w : M, w < Exp.exp b ∧ ∀ i < b, i ∈ w ↔ P i :=
  TruthLib.Arithmetic.LocalCoding.table_of_definable P b

/-- Some fibre of every bounded arithmetic function contains two words
which differ at the bit selected by this fibre. Both words have length at most B. -/
theorem oppositeBits {f : M → M} [Language.DefinableFunction₁ ℒₒᵣ f]
    (B : M) (bound : ∀ x < Exp.exp B, f x < B) :
    ∃ x < Exp.exp B, ∃ y < Exp.exp B, f x = f y ∧ f x ∈ x ∧ f x ∉ y := by
  let P := fun i : M => ∃ y < Exp.exp B, f y = i ∧ i ∉ y
  have : Language.DefinablePred ℒₒᵣ P := by unfold P; definability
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

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
lemma congr (h : Factors P) (e : ∀ x, P x ↔ Q x) : Factors Q := by
  obtain ⟨B, f, df, hb, U, h⟩ := h
  exact ⟨B, f, df, hb, U, fun x => (e x).symm.trans (h x)⟩

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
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
lemma ex (h : Factors P) : Factors (fun e : M => ∃ y : M, P (⟪y,e⟫)) := by
  classical
  obtain ⟨B, f, df, hb, U, h⟩ := h
  let R (e i : M) := ∃ y : M, f (⟪y,e⟫) = i
  have dR (e : M) : Language.DefinablePred ℒₒᵣ (R e) := by unfold R; definability
  have dR₂ : Language.DefinableRel ℒₒᵣ R := by unfold R; definability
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
    exact ⟨f (⟪y,e⟫), hb _, ((spec e).1.2 _ (hb _)).mpr ⟨y, rfl⟩, (h _).mp hy⟩
  · rintro ⟨i, hi, hg, hu⟩
    obtain ⟨y, rfl⟩ := ((spec e).1.2 i hi).mp hg
    exact ⟨y, (h _).mpr hu⟩

lemma all (h : Factors P) : Factors (fun e : M => ∀ y : M, P (⟪y,e⟫)) :=
  h.not.ex.not.congr (fun _ => by simp)

end Factors

private theorem packFinite (m : ℕ) : ∀ {n} (φ : Semiformula ℒₒᵣ (Fin m) n) (v : Fin m → M),
    ∃ p : M, ∃ ψ : Semisentence ℒₒᵣ (n+1), ∀ e : Fin n → M,
      Semiformula.Evalb (M := M) (p :> e) ψ ↔ Semiformula.Eval (M := M) e v φ := by
  induction m with
  | zero =>
    intro n φ v
    let ω := Rew.bind (L := ℒₒᵣ) (ξ₂ := Empty)
      (fun i : Fin n => (#i.succ : Semiterm ℒₒᵣ Empty (n+1)))
      (fun i : Fin 0 => i.elim0)
    refine ⟨0, ω ▹ φ, fun e => ?_⟩
    simp [ω, Semiformula.Evalb, Semiformula.eval_rew, Function.comp_def,
      Subsingleton.elim (fun i : Fin 0 => _) v]
  | succ m ih =>
    intro n φ v
    let ω := Rew.bind (L := ℒₒᵣ) (fun i : Fin n => (#i.succ : Semiterm ℒₒᵣ (Fin m) (n+1)))
      (Fin.cases (#0 : Semiterm ℒₒᵣ (Fin m) (n+1)) (fun i => &i))
    obtain ⟨p, ψ, hψ⟩ := ih (ω ▹ φ) (Fin.tail v)
    let terms : Fin ((n+1)+1) → Semiterm ℒₒᵣ Empty (n+3) :=
      #0 :> #1 :> fun i => #i.succ.succ.succ
    let θ : Semisentence ℒₒᵣ (n+1) := ∃¹ ∃¹ ((pairDef.val ⇜ ![#2,#0,#1]) ⋏ (ψ ⇜ terms))
    refine ⟨⟪p,v 0⟫, θ, fun e => ?_⟩
    have hterms (x y a : M) :
        (fun i => Semiterm.val (M := M) (x :> y :> a :> e) Empty.elim (terms i)) =
          x :> y :> e := by
      funext i; cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
    have hp (a x y : M) :
        Semiformula.Evalb (M := M) (x :> y :> a :> e) (pairDef.val ⇜ ![#2,#0,#1]) ↔ a = ⟪x,y⟫ := by
      simp [Semiformula.Evalb]
    have hv : (fun i : Fin (m+1) =>
        Semiterm.val (M := M) (v 0 :> e) (Fin.tail v)
          (Fin.cases (#0 : Semiterm ℒₒᵣ (Fin m) (n+1)) (fun j => &j) i)) = v := by
      funext i; cases i using Fin.cases <;> rfl
    have hω : Semiformula.Eval (M := M) (v 0 :> e) (Fin.tail v) (ω ▹ φ) ↔
        Semiformula.Eval (M := M) e v φ := by
      simp [ω, Semiformula.eval_rew, Function.comp_def, hv]
    change (∃ y x, Semiformula.Evalb (M := M) (x :> y :> ⟪p,v 0⟫ :> e) (pairDef.val ⇜ ![#2,#0,#1]) ∧
      Semiformula.Evalb (M := M) (x :> y :> ⟪p,v 0⟫ :> e) (ψ ⇜ terms)) ↔ _
    simp only [hp, pair_ext_iff, Semiformula.Evalb, Semiformula.eval_substs, Function.comp_def, hterms]
    simpa using (hψ (v 0 :> e)).trans hω

/-- Any arithmetic relation definable with parameters admits a single numerical
parameter and a standard parameter-free formula in the extra slot. -/
theorem packParameters {R : (Fin n → M) → Prop} (hR : Language.Definable ℒₒᵣ R) :
    ∃ p : M, ∃ ψ : Semisentence ℒₒᵣ (n+1), ∀ e : Fin n → M,
      Semiformula.Evalb (M := M) (p :> e) ψ ↔ R e := by
  classical
  let : Inhabited M := ⟨0⟩
  obtain ⟨φ, hφ⟩ := hR.definable
  let f (x : M) : Fin (φ.fvarList.length+1) :=
    ⟨φ.idxOfFVar x, Nat.lt_succ_of_le (List.idxOf_le_length ..)⟩
  obtain ⟨p, ψ, hψ⟩ := packFinite _ (Rew.rewriteMap f ▹ φ) (fun i => φ.enumerateFVar i.val)
  refine ⟨p, ψ, fun e => (hψ e).trans ?_⟩
  rw [Semiformula.eval_rewriteMap]
  exact (Semiformula.eval_enumerateFVar_idxOfFVar_eq_id φ e).trans (hφ.iff e)

end TruthLib.DefinableElements
