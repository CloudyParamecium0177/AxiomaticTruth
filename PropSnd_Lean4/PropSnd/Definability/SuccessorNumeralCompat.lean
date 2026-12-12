import PropSnd.Definability.CanonicalTruth

/-! # Closure of the canonical successor numerals under term operations -/
namespace PropSnd.Definability
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic

variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

@[simp] theorem successorNumeral_termShift (x : M) :
    termShift ℒₒᵣ (successorNumeral x) = successorNumeral x := by
  haveI : 𝚺₁-Function₁ (successorNumeral : M → M) := succNum_defined.to_definable
  induction x using paInd
  · definability
  case z => simp [Bootstrapping.Arithmetic.zero, qqFunc_absolute, qqFuncN_eq_qqFunc]
  case step x ih =>
    have hc := successorNumeral_closed x
    simp only [successorNumeral_succ, qqAdd]
    rw [termShift_func (L := ℒₒᵣ) (by simp)
      (by simp [hc.isUTerm, Bootstrapping.Arithmetic.one, qqFunc_absolute, qqFuncN_eq_qqFunc])]
    simp [ih, hc.isUTerm, Bootstrapping.Arithmetic.one, qqFunc_absolute, qqFuncN_eq_qqFunc]

@[simp] theorem successorNumeral_termBShift (x : M) :
    termBShift ℒₒᵣ (successorNumeral x) = successorNumeral x := by
  haveI : 𝚺₁-Function₁ (successorNumeral : M → M) := succNum_defined.to_definable
  induction x using paInd
  · definability
  case z => simp [Bootstrapping.Arithmetic.zero, qqFunc_absolute, qqFuncN_eq_qqFunc]
  case step x ih =>
    have hc := successorNumeral_closed x
    simp [qqAdd, ih, hc.isUTerm, Bootstrapping.Arithmetic.one, qqFunc_absolute, qqFuncN_eq_qqFunc]

@[simp] theorem successorNumeral_termSubst (x : M) {n m w : M}
    (_ : IsSemitermVec ℒₒᵣ n m w) :
    termSubst ℒₒᵣ w (successorNumeral x) = successorNumeral x := by
  haveI : 𝚺₁-Function₁ (successorNumeral : M → M) := succNum_defined.to_definable
  induction x using paInd
  · definability
  case z => simp [Bootstrapping.Arithmetic.zero, qqFunc_absolute, qqFuncN_eq_qqFunc]
  case step x ih =>
    have hc := successorNumeral_closed x
    simp only [successorNumeral_succ, qqAdd]
    rw [termSubst_func (L := ℒₒᵣ) (by simp)
      (by simp [hc.isUTerm, Bootstrapping.Arithmetic.one, qqFunc_absolute, qqFuncN_eq_qqFunc])]
    simp [ih, hc.isUTerm, Bootstrapping.Arithmetic.one, qqFunc_absolute, qqFuncN_eq_qqFunc]

/-- Replacing the displayed variable by a canonical successor numeral
preserves internal freeness. This applies to nonstandard formula codes too. -/
theorem canonicalInstance_fvFree {p : M} (hp : IsSemiformula ℒₒᵣ 1 p ∧ shift ℒₒᵣ p = p) (x : M) :
    IsSemiformula ℒₒᵣ 0 (canonicalInstance p x) ∧
      shift ℒₒᵣ (canonicalInstance p x) = canonicalInstance p x := by
  let t := successorNumeral x
  have ht : IsSemiterm ℒₒᵣ 0 t := successorNumeral_closed x
  have hv : IsSemitermVec ℒₒᵣ 1 0 (?[t] : M) := by simp [ht]
  refine ⟨IsSemiformula.substs1 ht hp.1, ?_⟩
  unfold canonicalInstance substs1
  rw [shift_substs hp.1 hv, hp.2, termShiftVec_cons₁ ht.isUTerm, show termShift ℒₒᵣ t = t from successorNumeral_termShift x]

end PropSnd.Definability
