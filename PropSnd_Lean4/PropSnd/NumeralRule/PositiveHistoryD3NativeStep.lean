import PropSnd.NumeralRule.PositiveHistoryD3InheritedNative
import PropSnd.NumeralRule.PositiveHistoryD3AtSuccessorQuote

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment LO.Entailment.FiniteContext
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness PropSnd.Definability
open PropSnd.NumeralRule.WitnessVectorBase
open NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance d3NativeStepDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev Tm (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V:=V) (L:=ℒₒᵣ)

open private pure_generalize from PropSnd.NumeralRule.PositiveHistoryOpenCloseThree in
private theorem native_close_two (A : F V 2) (hA : A.shift=A)
    (h : 𝓣open ⊢ A.subst ![&'0,&'1]) :
    𝓣open ⊢ ∀' ∀' A := by
  let P : F V 1 := A.subst ![#'0,(&'0).bShift]
  have hP : P.free = A.subst ![&'0,&'1] := by
    simp [P,Bootstrapping.Semiformula.free,Bootstrapping.Semiformula.shift_substs,
      Bootstrapping.Semiformula.substs_substs,hA]
  have hR : (∀' A).free = ∀' P := by
    simp [P,Bootstrapping.Semiformula.free,Bootstrapping.SemitermVec.q,hA]
  exact pure_generalize (hR.symm ▸ pure_generalize (hP.symm ▸ h))

open private oneMatrix_closed from PropSnd.NumeralRule.WitnessTupleActualPrepend in
open private quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof in
open private sNum_shift from PropSnd.NumeralRule.PositiveHistoryD3FreshNative in
private theorem d3OpenBody_shift (i K : V) : (d3OpenBody i K).shift = d3OpenBody i K := by
  simp [d3OpenBody,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed,
    ←Bootstrapping.Semiterm.bShift_shift_comm,sNum_shift,
    oneMatrix_closed (Internal.only_template vectorNamedProvability K i)]

private theorem orCases (A B C : F V 0) :
    𝓣open ⊢ (A ➝ C) ➝ (B ➝ C) ➝ (A ⋎ B) ➝ C := by
  classical
  cl_prover

set_option maxHeartbeats 1800000 in
theorem native_d3Open_step (i K : V) (hD : 𝓣open ⊢ d3Open i K) :
    𝓣open ⊢ d3Open (i+1) K := by
  classical
  apply native_close_two (d3OpenBody (i+1) K) (d3OpenBody_shift (i+1) K)
  let p : Tm V := &'1
  let q : Tm V := &'0
  change 𝓣open ⊢ (d3OpenBody (i+1) K).subst ![q,p]
  rw [d3OpenBody_apply]
  let S := d3AtSuccNative i K p q
  let A := d3RankPred i K p
  let B := d3FreshBranch i K p
  let C := d3RankPred (i+1) K q
  have hI : [S] ⊢[𝓣open] A ➝ C := native_d3_inherited_branch i K p q hD
  have hF : [S] ⊢[𝓣open] B ➝ C := by
    change [S] ⊢[𝓣open] B ➝ d3RankPred (i+1) K q
    rw [d3RankPred_succ]
    exact C!_trans (native_d3_fresh_branch i K p q hD) or₂!
  have hDisj := orCases A B C
  have hCases : [S] ⊢[𝓣open] d3RankPred (i+1) K p ➝ C := by
    rw [d3RankPred_succ]
    exact (of'! hDisj) ⨀ hI ⨀ hF
  have hClosed : 𝓣open ⊢ S ➝ d3RankPred (i+1) K p ➝ C := deduct'! hCases
  exact C!_trans (native_d3AtSucc i K p q) hClosed

end
end PropSnd.NumeralRule.PositiveHistory
