import PropSnd.Reflection.FoundationEnvTerms
import PropSnd.Definability.CanonicalTermValue

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Witness
open PropSnd.Definability.CanonicalTermValue (value valueDefined value_bvar value_fvar recursor)
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def tvalESigmaGraph : 𝚺₁.Semisentence 3 :=
  .mkSigma “y env t. ∃ e, !pairDef e env t ∧ !tvalProg.graph y e”

private instance tvalESigmaDefined : 𝚺₁-Function₂ (tvalE : V → V → V) via tvalESigmaGraph :=
  .mk fun v => by simp [tvalESigmaGraph, (Program.impl (V := V) tvalProg).spec.iff, tvalE]

private instance tvalESigma {Γ : Polarity} {m : ℕ} : Γ-[m+1]-Function₂ (tvalE : V → V → V) :=
  .of_sigmaOne tvalESigmaDefined.to_definable

private theorem sourceValueFunc {b free k f w : V}
    (hf : (ℒₒᵣ).IsFunc k f) (hw : IsUTermVec ℒₒᵣ k w) :
    value b free (^func k f w) =
      if k = 0 then (if f = 0 then 0 else 1) else
        (if f = 0 then value b free w.[0] + value b free w.[1]
          else value b free w.[0] * value b free w.[1]) := by
  have hcodes : (k = 0 ∧ f = 0) ∨ (k = 0 ∧ f = 1) ∨ (k = 2 ∧ f = 0) ∨ (k = 2 ∧ f = 1) := by
    simpa [isFunc_def, LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.func_def_LOR] using hf
  unfold value
  rw [recursor.result_func' hf hw]
  rcases hcodes with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp [recursor, LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.coe_oneIndex_eq]
  · simp [recursor, LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.coe_oneIndex_eq]
  · let z := recursor.resultVec ℒₒᵣ ![b,free] 2 w
    have hfold : recursor.func (![b,free] : Fin 2 → V) 2 0 w z = z.[0] + z.[1] := by
      simp [recursor, LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.coe_addIndex_eq]
    change recursor.func (![b,free] : Fin 2 → V) 2 0 w z = _
    rw [hfold]
    unfold z
    rw [recursor.nth_resultVec ℒₒᵣ _ hw (by simp : (0 : V) < 2),
      recursor.nth_resultVec ℒₒᵣ _ hw (by simp : (1 : V) < 2)]
    simp
  · let z := recursor.resultVec ℒₒᵣ ![b,free] 2 w
    have hfold : recursor.func (![b,free] : Fin 2 → V) 2 1 w z = z.[0] * z.[1] := by
      simp [recursor, LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.coe_addIndex_eq,
        LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.coe_mulIndex_eq]
    change recursor.func (![b,free] : Fin 2 → V) 2 1 w z = _
    rw [hfold]
    unfold z
    rw [recursor.nth_resultVec ℒₒᵣ _ hw (by simp : (0 : V) < 2),
      recursor.nth_resultVec ℒₒᵣ _ hw (by simp : (1 : V) < 2)]
    simp

/-- Arithmetic value is preserved in the old named satisfaction semantics.
The environment compatibility is only for the internal terms' legal bound
slots and the separately coded free-variable assignment. -/
theorem foundationEnvTerm_value {t n w b free e : V}
    (ht : IsSemiterm ℒₒᵣ n t)
    (hb : ∀ i < n, tvalE e w.[i] = b.[i])
    (hf : ∀ i, lookupE e (i*2+1) = free.[i]) :
    tvalE e (foundationEnvTerm w t) = value b free t := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · exact HierarchySymbol.DefinableRel.comp (Γ := 𝚺) (m := 0) (k := 1) (P := Eq) HierarchySymbol.DefinableRel.eq
      (HierarchySymbol.DefinableFunction₂.comp (F := (tvalE : V → V → V)) (hF := tvalESigmaDefined.to_definable)
        (HierarchySymbol.DefinableFunction.const e)
        (HierarchySymbol.DefinableFunction₂.comp (F := (foundationEnvTerm : V → V → V)) (hF := foundationEnvTerm_definable)
          (HierarchySymbol.DefinableFunction.const w) (HierarchySymbol.DefinableFunction.var (0 : Fin 1))))
      (HierarchySymbol.DefinableFunction₃.comp (F := fun t b f : V => value b f t) (hF := valueDefined.to_definable)
        (HierarchySymbol.DefinableFunction.var (0 : Fin 1))
        (HierarchySymbol.DefinableFunction.const b) (HierarchySymbol.DefinableFunction.const free))
  · intro i hi
    simpa only [foundationEnvTerm_bvar, value_bvar] using hb i hi
  · intro i
    simpa only [foundationEnvTerm_fvar, tvalE_var, value_fvar] using hf i
  · intro k f ws hfun hw ih
    rw [sourceValueFunc hfun hw.isUTerm, foundationEnvTerm_arity hfun hw.isUTerm]
    by_cases hk : k = 0
    · by_cases h : f = 0
      · simp [hk,h]
      · have h2 : tvalE e (2 : V) = 1 := by
          simpa [Code.succ] using (tvalE_succ e (0 : V)).trans (by simp)
        simp [hk,h,h2]
    · have hs : k = 2 := by
        rcases LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isFunc_iff_LOR.mp hfun with h | h | h | h
        · exact (hk h.1).elim
        · exact (hk h.1).elim
        · exact h.1
        · exact h.1
      have h0 : (0 : V) < k := by simp [hs]
      have h1 : (1 : V) < k := by simp [hs]
      by_cases he : f = 0
      · simp [hk,he,ih 0 h0,ih 1 h1]
      · simp [hk,he,ih 0 h0,ih 1 h1]

end PropSnd.Reflection
