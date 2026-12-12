import PropSnd.Definability.CanonicalTermValue

/-! # The evaluation of internally shifted terms and substitutions -/
namespace PropSnd.Definability.CanonicalTermValue
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open LO.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

set_option maxHeartbeats 700000 in
/-- Prepending one bound value and shifting the code commute with evaluation.
There is no standardness assumption on the internally legal term. -/
theorem value_termBShift (b f a t : M) (ht : IsUTerm ℒₒᵣ t) :
    value (a ∷ b) f (termBShift ℒₒᵣ t) = value b f t := by
  haveI : 𝚺₁-Function₃ (fun t b f : M => value b f t) := valueDefined.to_definable
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · exact HierarchySymbol.DefinableRel.comp (Γ := 𝚺) (m := 0) (k := 1) (P := Eq) HierarchySymbol.DefinableRel.eq
      (HierarchySymbol.DefinableFunction₃.comp (F := fun t b f => value b f t)
        (HierarchySymbol.DefinableFunction₁.comp (F := termBShift ℒₒᵣ) (HierarchySymbol.DefinableFunction.var (0 : Fin 1)))
        (HierarchySymbol.DefinableFunction.const (a ∷ b)) (HierarchySymbol.DefinableFunction.const f))
      (HierarchySymbol.DefinableFunction₃.comp (F := fun t b f => value b f t)
        (HierarchySymbol.DefinableFunction.var (0 : Fin 1))
        (HierarchySymbol.DefinableFunction.const b) (HierarchySymbol.DefinableFunction.const f))
  · intro z
    simp
  · intro x
    simp
  · intro k g v hg hv ih
    rw [termBShift_func hg hv]
    let w := termBShiftVec ℒₒᵣ k v
    have hw : IsUTermVec ℒₒᵣ k w := ⟨(len_termBShiftVec hv).symm, fun i hi => by rw [nth_termBShiftVec hv hi]; exact (hv.nth hi).isSemiterm.termBShift.isUTerm⟩
    change value (a ∷ b) f (^func k g w) = value b f (^func k g v)
    simp only [value, recursor.result_func' hg hv, recursor.result_func' hg hw]
    have hvec : recursor.resultVec ℒₒᵣ ![a ∷ b,f] k w =
        recursor.resultVec ℒₒᵣ ![b,f] k v := by
      apply nth_ext' k (by simp [hw]) (by simp [hv])
      intro i hi
      rw [recursor.nth_resultVec ℒₒᵣ _ hw hi, recursor.nth_resultVec ℒₒᵣ _ hv hi]
      change value (a ∷ b) f w.[i] = value b f v.[i]
      simpa only [w, nth_termBShiftVec hv hi] using ih i hi
    rw [hvec]
    rfl

/-- The bound variable inserted by the quantifier lift reads the new head. -/
@[simp] theorem value_qVec_zero (a b f w : M) :
    value (a ∷ b) f (qVec ℒₒᵣ w).[0] = a := by
  simp [qVec]

/-- Every old entry keeps its value at its successor index under the lift. -/
theorem value_qVec_succ (a b f k w i : M) (hw : IsUTermVec ℒₒᵣ k w) (hi : i < k) :
    value (a ∷ b) f (qVec ℒₒᵣ w).[(i+1)] = value b f w.[i] := by
  simp [qVec, ← hw.lh, nth_termBShiftVec hw hi]
  exact
    value_termBShift b f a w.[i] (hw.nth hi)

end PropSnd.Definability.CanonicalTermValue
