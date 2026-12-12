import PropSnd.Definability.CanonicalTermValue

namespace PropSnd.Definability.CanonicalTermValue
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic (qqAdd qqMul qqFunc_absolute)
variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

set_option maxHeartbeats 2000000 in
theorem value_termSubst {n m w u b f t : M}
    (hw : IsSemitermVec ℒₒᵣ n m w)
    (he : ∀ i < n, value b f w.[i] = u.[i])
    (ht : IsSemiterm ℒₒᵣ n t) :
    value b f (termSubst ℒₒᵣ w t) = value u f t := by
  haveI : 𝚺₁-Function₃ (fun t b f : M => value b f t) := valueDefined.to_definable
  apply IsSemiterm.induction 𝚺 (P := fun t => value b f (termSubst ℒₒᵣ w t) = value u f t) ?_ ?_ ?_ ?_ t ht
  · exact HierarchySymbol.DefinableRel.comp (P := Eq) (by definability)
      (HierarchySymbol.DefinableFunction₃.comp (F := fun t b f => value b f t)
        (HierarchySymbol.DefinableFunction₂.comp (F := termSubst ℒₒᵣ)
          (HierarchySymbol.DefinableFunction.const w) (HierarchySymbol.DefinableFunction.nth _ 0))
        (HierarchySymbol.DefinableFunction.const b) (HierarchySymbol.DefinableFunction.const f))
      (HierarchySymbol.DefinableFunction₃.comp (F := fun t b f => value b f t)
        (HierarchySymbol.DefinableFunction.nth _ 0)
        (HierarchySymbol.DefinableFunction.const u) (HierarchySymbol.DefinableFunction.const f))
  · intro i hi; simpa using he i hi
  · intro i; simp
  · intro k r v hr hv ih
    rw [termSubst_func hr hv.isUTerm]
    let v' := termSubstVec ℒₒᵣ k w v
    have hv' : IsSemitermVec ℒₒᵣ k m v' := hw.termSubstVec hv
    change value b f (^func k r v') = value u f (^func k r v)
    simp only [value, recursor.result_func' hr hv.isUTerm, recursor.result_func' hr hv'.isUTerm]
    have hvec : recursor.resultVec ℒₒᵣ ![b,f] k v' =
        recursor.resultVec ℒₒᵣ ![u,f] k v := by
      apply nth_ext' k (by simp [hv'.isUTerm]) (by simp [hv.isUTerm])
      intro i hi
      rw [recursor.nth_resultVec ℒₒᵣ _ hv'.isUTerm hi, recursor.nth_resultVec ℒₒᵣ _ hv.isUTerm hi]
      change value b f v'.[i] = value u f v.[i]
      simpa only [v', nth_termSubstVec hv.isUTerm hi] using ih i hi
    rw [hvec]
    rfl

end PropSnd.Definability.CanonicalTermValue

namespace PropSnd.Definability.CanonicalTermValue
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open LO.FirstOrder.Arithmetic.Bootstrapping
variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

theorem value_termSubstVec_nth {n m w u b f k v i : M}
    (hw : IsSemitermVec ℒₒᵣ n m w)
    (he : ∀ i < n, value b f w.[i] = u.[i])
    (hv : IsSemitermVec ℒₒᵣ k n v) (hi : i < k) :
    value b f (termSubstVec ℒₒᵣ k w v).[i] = value u f v.[i] := by
  rw [nth_termSubstVec hv.isUTerm hi]
  exact value_termSubst hw he (hv.nth hi)

end PropSnd.Definability.CanonicalTermValue
