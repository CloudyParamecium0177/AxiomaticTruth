import PropSnd.NumeralRule.PositiveHistoryD3ContextLogic
import PropSnd.NumeralRule.PositiveHistoryD3OpenBase

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment LO.Entailment.FiniteContext
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness PropSnd.Definability
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance d3OpenApplyDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev Tm (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ

def d3AtNative (i K : V) (u q : Tm V) : F V 0 :=
  (⌜normalFormula d3AtGraph⌝ : F V 4).subst ![q,SNum i,SNum K,u]

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
def d3RankPred (i K : V) (u : Tm V) : F V 0 :=
  (oneMatrix 0 (Internal.template vectorNamedProvability i K)).subst ![u]

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
theorem d3OpenBody_apply (i K : V) (u q : Tm V) :
    (d3OpenBody i K).subst ![q,u] = d3AtNative i K u q ➝ d3RankPred i K u ➝ d3RankPred i K q := by
  have e (w : V) : (SNum w).bShift.bShift.subst ![q,u] = SNum w := by
    let vs : Bootstrapping.SemitermVec V ℒₒᵣ 2 0 := ![q,u]
    apply Bootstrapping.Semiterm.ext
    change termSubst ℒₒᵣ vs.val (termBShift ℒₒᵣ (termBShift ℒₒᵣ (successorNumeral w))) =
      successorNumeral w
    simp only [successorNumeral_termBShift,successorNumeral_termSubst w vs.isSemitermVec]
  simp [d3OpenBody,d3AtNative,d3RankPred,Bootstrapping.Semiformula.substs_substs,e]

theorem native_d3_open_use {Γ : List (F V 0)} (i K : V) (u q : Tm V)
    (h : 𝓣open ⊢ d3Open i K)
    (hG : Γ ⊢[𝓣open] d3AtNative i K u q)
    (hU : Γ ⊢[𝓣open] d3RankPred i K u) :
    Γ ⊢[𝓣open] d3RankPred i K q := by
  classical
  have h' := TProof.specialize₂! (φ:=d3OpenBody i K) h q u
  rw [d3OpenBody_apply] at h'
  exact (of'! h') ⨀ hG ⨀ hU

open private openConsequenceBody_instance from PropSnd.NumeralRule.PositiveHistoryOpenConsequenceStep in
theorem native_d3_consequence_use {Γ : List (F V 0)} (i K : V) (q v c : Tm V)
    (hQ : Γ ⊢[𝓣open] d3RankPred i K q)
    (hG : Γ ⊢[𝓣open] openImpGraph c q v)
    (hS : Γ ⊢[𝓣open] openSentGuard v)
    (hB : Γ ⊢[𝓣open] openVectorCheck (SNum K) c) :
    Γ ⊢[𝓣open] d3RankPred i K v := by
  classical
  let P := Internal.template vectorNamedProvability i K
  have h : 𝓣open ⊢ openConsequence K P :=
    (tprovable_iff_provable (V:=V) (L:=ℒₒᵣ) (T:=𝗣𝗔)).mpr (native_open_consequence_all i K)
  have hi := TProof.specialize₃! (φ:=openConsequenceBody K P) h q v c
  rw [openConsequenceBody_instance] at hi
  exact (of'! hi) ⨀ hB ⨀ hS ⨀ hG ⨀ hQ

end
end PropSnd.NumeralRule.PositiveHistory
