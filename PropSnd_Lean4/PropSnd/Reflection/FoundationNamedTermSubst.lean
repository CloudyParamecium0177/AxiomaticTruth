import PropSnd.Reflection.FoundationNamedTerms
import PropSnd.Reflection.FoundationEnvTerms

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def replaceTermSigmaProgram : Program :=
  .replaceTerm (.fst .arg) (.fst (.snd .arg)) (.snd (.snd .arg))

private def replaceTermSigmaGraph : 𝚺₁.Semisentence 4 := .mkSigma
  “y x r t. ∃ q a, !pairDef q r t ∧ !pairDef a x q ∧ !replaceTermSigmaProgram.graph y a”

private instance replaceTermSigma_defined : 𝚺₁-Function₃ (Code.replaceTerm : V → V → V → V)
    via replaceTermSigmaGraph := .mk fun v => by
  simp [replaceTermSigmaGraph, (Program.impl (V := V) replaceTermSigmaProgram).spec.iff,
    -Code.interp_replaceT]
  rfl

instance replaceTermSigma_definable : 𝚺₁-Function₃ (Code.replaceTerm : V → V → V → V) :=
  replaceTermSigma_defined.to_definable

private instance foundationNamedTerm_rank {Γ : Polarity} {m : ℕ} :
    Γ-[m+1]-Function₂ (foundationNamedTerm : V → V → V) :=
  .of_sigmaOne foundationNamedTerm_definable

private instance replaceTermSigma_rank {Γ : Polarity} {m : ℕ} :
    Γ-[m+1]-Function₃ (Code.replaceTerm : V → V → V → V) :=
  .of_sigmaOne replaceTermSigma_definable

set_option maxHeartbeats 400000 in
/-- Lift a pointwise comparison of de Bruijn substitution against named
replacement through every arithmetically coded term, including nonstandard
codes. Free indices are not changed by Foundation bound substitution. -/
theorem foundationNamedTerm_subst_of_entries {n m w d d' name r t : V}
    (hw : IsSemitermVec ℒₒᵣ n m w) (ht : IsSemiterm ℒₒᵣ n t)
    (hb : ∀ i < n,
      foundationNamedTerm d' w.[i] =
        Code.replaceTerm name r (Code.variableTerm ((d-(i+1))*2)))
    (hf : ∀ i, name ≠ i*2+1) :
    foundationNamedTerm d' (termSubst ℒₒᵣ w t) =
      Code.replaceTerm name r (foundationNamedTerm d t) := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · exact HierarchySymbol.DefinableRel.comp (Γ := 𝚺) (m := 0) (k := 1) (P := Eq) HierarchySymbol.DefinableRel.eq
      (HierarchySymbol.DefinableFunction₂.comp (F := (foundationNamedTerm : V → V → V)) (hF := foundationNamedTerm_definable)
        (HierarchySymbol.DefinableFunction.const d')
        (HierarchySymbol.DefinableFunction₂.comp (F := (termSubst (V := V) ℒₒᵣ))
          (HierarchySymbol.DefinableFunction.const w) (HierarchySymbol.DefinableFunction.var (0 : Fin 1))))
      (HierarchySymbol.DefinableFunction₃.comp (F := (Code.replaceTerm : V → V → V → V)) (hF := replaceTermSigma_definable)
        (HierarchySymbol.DefinableFunction.const name) (HierarchySymbol.DefinableFunction.const r)
        (HierarchySymbol.DefinableFunction₂.comp (F := (foundationNamedTerm : V → V → V)) (hF := foundationNamedTerm_definable)
          (HierarchySymbol.DefinableFunction.const d) (HierarchySymbol.DefinableFunction.var (0 : Fin 1))))
  · intro i hi
    simpa only [termSubst_bvar, foundationNamedTerm_bvar] using hb i hi
  · intro i
    simp only [termSubst_fvar, foundationNamedTerm_fvar, Code.sub_variableTerm, if_neg (Ne.symm (hf i))]
  · intro k f v hfun hv ih
    rw [termSubst_func hfun hv.isUTerm,
      foundationNamedTerm_arity hfun (hw.termSubstVec hv).isUTerm,
      foundationNamedTerm_arity hfun hv.isUTerm]
    by_cases hk : k = 0
    · by_cases he : f = 0
      · simp [hk,he]
      · have h2 : Code.replaceTerm name r (2 : V) = 2 := by
          have h := Code.sub_succ name r (0 : V)
          simpa [Code.succ] using h
        simp [hk,he,h2]
    · have hsize : k = 2 := by
        rcases LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isFunc_iff_LOR.mp hfun with h | h | h | h
        · exact (hk h.1).elim
        · exact (hk h.1).elim
        · exact h.1
        · exact h.1
      have h0 : (0 : V) < k := by simp [hsize]
      have h1 : (1 : V) < k := by simp [hsize]
      rw [if_neg hk, if_neg hk, nth_termSubstVec hv.isUTerm h0,
        nth_termSubstVec hv.isUTerm h1, ih 0 h0, ih 1 h1]
      by_cases he : f = 0 <;> simp [he]

/-- Literal replacement at the target term level lifts from the actual
used entries of the bound environment. -/
theorem foundationEnvTerm_replace_of_entries {n t w w' name r : V}
    (ht : IsSemiterm ℒₒᵣ n t)
    (hb : ∀ i < n, w'.[i] = Code.replaceTerm name r w.[i])
    (hf : ∀ i, name ≠ i*2+1) :
    foundationEnvTerm w' t = Code.replaceTerm name r (foundationEnvTerm w t) := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · exact HierarchySymbol.DefinableRel.comp (Γ := 𝚺) (m := 0) (k := 1) (P := Eq) HierarchySymbol.DefinableRel.eq
      (HierarchySymbol.DefinableFunction₂.comp (F := (foundationEnvTerm : V → V → V)) (hF := foundationEnvTerm_definable)
        (HierarchySymbol.DefinableFunction.const w') (HierarchySymbol.DefinableFunction.var (0 : Fin 1)))
      (HierarchySymbol.DefinableFunction₃.comp (F := (Code.replaceTerm : V → V → V → V)) (hF := replaceTermSigma_definable)
        (HierarchySymbol.DefinableFunction.const name) (HierarchySymbol.DefinableFunction.const r)
        (HierarchySymbol.DefinableFunction₂.comp (F := (foundationEnvTerm : V → V → V)) (hF := foundationEnvTerm_definable)
          (HierarchySymbol.DefinableFunction.const w) (HierarchySymbol.DefinableFunction.var (0 : Fin 1))))
  · intro i hi
    simpa only [foundationEnvTerm_bvar] using hb i hi
  · intro i
    simp only [foundationEnvTerm_fvar, Code.sub_variableTerm, if_neg (Ne.symm (hf i))]
  · intro k f v hfun hv ih
    rw [foundationEnvTerm_arity hfun hv.isUTerm, foundationEnvTerm_arity hfun hv.isUTerm]
    by_cases hk : k = 0
    · by_cases he : f = 0
      · simp [hk,he]
      · have h2 : Code.replaceTerm name r (2 : V) = 2 := by
          simpa [Code.succ] using Code.sub_succ name r (0 : V)
        simp [hk,he,h2]
    · have hsize : k = 2 := by
        rcases LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isFunc_iff_LOR.mp hfun with h | h | h | h
        · exact (hk h.1).elim
        · exact (hk h.1).elim
        · exact h.1
        · exact h.1
      have h0 : (0 : V) < k := by simp [hsize]
      have h1 : (1 : V) < k := by simp [hsize]
      rw [if_neg hk, if_neg hk, ih 0 h0, ih 1 h1]
      by_cases he : f = 0 <;> simp [he]

end PropSnd.Reflection
