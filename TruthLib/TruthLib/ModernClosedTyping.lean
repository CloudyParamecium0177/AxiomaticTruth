import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions

namespace TruthLib.DefinableElements
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Bootstrapping.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Closed-term substitution in a semisentence yields a legal closed sentence,
even for arbitrary model-internal codes. -/
theorem closedInstance_typing {f t : M} (hf : (ℒₒᵣ).IsSemisentence 1 f)
    (ht : (ℒₒᵣ).IsClosedSemiterm 0 t) :
    (ℒₒᵣ).IsSemisentence 0 (Bootstrapping.subst ℒₒᵣ (adjoin t 0) f) := by
  have hw : IsSemitermVec ℒₒᵣ (1 : M) 0 (adjoin t 0) := by simp [ht.isSemiterm]
  exact hf.subst hw (by simp [ht.isSemiterm.isUTerm, ht.termShift_eq])

/-- Literal vacuity for the actual Foundation code: no induction on a
standard template is involved.  Substitution composition factors the
instance through an empty substitution. -/
theorem vacuousClosedInstance {s t : M} (hs : (ℒₒᵣ).IsSemisentence 0 s)
    (ht : (ℒₒᵣ).IsClosedSemiterm 0 t) :
    (ℒₒᵣ).IsSemisentence 1 s ∧ Bootstrapping.subst ℒₒᵣ (adjoin t 0) s = s := by
  have hid : Bootstrapping.subst ℒₒᵣ (0 : M) s = s :=
    subst_eq_self hs.isSemiformula (by simp) (by simp)
  have he : IsSemitermVec ℒₒᵣ (0 : M) 1 0 := by simp
  have hw : IsSemitermVec ℒₒᵣ (1 : M) 0 (adjoin t 0) := by simp [ht.isSemiterm]
  have hcmp := substs_substs hs.isSemiformula hw he
  rw [hid, termSubstVec_nil, hid] at hcmp
  exact ⟨hid ▸ hs.subst he (by simp), hcmp⟩

/-- Exactly the legal sentence codes admit a presentation. In particular the
least-template reading rejects nonsentences without a separate dynamic test. -/
theorem closedPresentation_iff (s : M) :
    (ℒₒᵣ).IsSemisentence 0 s ↔
      ∃ f t : M, (ℒₒᵣ).IsSemisentence 1 f ∧ (ℒₒᵣ).IsClosedSemiterm 0 t ∧
        s = Bootstrapping.subst ℒₒᵣ (adjoin t 0) f := by
  constructor
  · intro hs
    have h0 : (ℒₒᵣ).IsClosedSemiterm 0 (𝟎 : M) := by
      apply Language.IsClosedSemiterm.of_termShift_eq
      · simp [Bootstrapping.Arithmetic.zero, qqFunc_absolute, qqFuncN_eq_qqFunc]
      · simp [Bootstrapping.Arithmetic.zero, qqFunc_absolute, qqFuncN_eq_qqFunc]
    have hv := vacuousClosedInstance hs h0
    exact ⟨s, _, hv.1, h0, hv.2.symm⟩
  · rintro ⟨f, t, hf, ht, rfl⟩
    exact closedInstance_typing hf ht

end TruthLib.DefinableElements
