import PropSnd.NumeralRule.NativeD2Consequence
import PropSnd.NumeralRule.NativeD3Closure

/-! The binary universally closed consequence theorem used in STEP.
Specialize the D3 closure constructor at the actual variable-term D2
producer. No lift law or proof witness is left among its hypotheses. -/
namespace PropSnd.NumeralRule.NativeD2Literal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Definability PropSnd.Witness FinitePAProof
open PositiveHistory NativeDeductionMonoShape
open NativeDeductive (F name nu nu_bShift)
open WitnessVectorBase
open NativeFixedNormalize (SNum)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
open private quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof
open private readHC from PropSnd.NumeralRule.NativeD3Transfer

abbrev link := NativeD3PR.HC

theorem link_read (v : Fin 3 → V) :
    Semiformula.Evalbm V v link ↔ Code.Sent (v 2) ∧ VBase (v 0) (Code.imp (v 1) (v 2)) :=
  readHC v

def conseqBody (i K : V) : F V 2 :=
  (⌜link⌝ : F V 3).subst ![(SNum K).bShift.bShift,#'1,#'0] ➝
    (rankPayload i K).subst ![#'1] ➝ (rankPayload i K).subst ![#'0]

def conseq (i K : V) : F V 0 := ∀' ∀' conseqBody i K

theorem conseqBody_instance (i K : V) (p q : Tm V) :
    (conseqBody i K).subst ![q,p] =
      (⌜link⌝ : F V 3).subst ![SNum K,p,q] ➝ R i K p ➝ R i K q := by
  have e : SNum K = nu K := rfl
  simp [conseqBody,R,d3RankPred,rankPayload,Bootstrapping.Semiformula.substs_substs,e]

theorem conseqBody_shift (i K : V) : (conseqBody i K).shift = conseqBody i K := by
  have e : SNum K = nu K := rfl
  simp [conseqBody,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed,
    rankPayload_shift,e]

theorem conseq_shift (i K : V) : (conseq i K).shift = conseq i K := by
  simp [conseq,conseqBody_shift]

theorem conseq_eq (i K : V) : conseq i K = NativeD3PR.closure i K := by
  have e : SNum K = nu K := rfl
  simp only [conseq,conseqBody,e,nu_bShift,NativeD3PR.closure,NativeD3PR.introBody,link]

def conseqProofP := NativeD3PR.concludeP liftP
def conseqTargetP := NativeD3PR.closureTargetP

theorem conseqProofP_primrec : Primrec (Native.run conseqProofP) := Native.run_primrec _

theorem conseqTargetP_exact (i K : V) :
    conseqTargetP.eval ⟪i,K⟫ = (conseq i K).val := by
  rw [conseq_eq]
  exact NativeD3PR.closureTargetP_exact i K

attribute [local irreducible] liftP

theorem conseqProofP_checked (i K : V) :
    Proof 0 (conseqProofP.eval ⟪i,K⟫) (conseq i K).val := by
  rw [conseq_eq]
  exact NativeD3PR.concludeP_checked liftP i K (lift_checked i K (name 2) (name 1) (name 0))

def verifyBinaryConsequence : Sentence ℒₒᵣ :=
  “∀ i K u, !pairDef u i K → ∃ d f, !conseqProofP.graph d u ∧
     !conseqTargetP.graph f u ∧ !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

attribute [local irreducible] conseqProofP conseqTargetP in
theorem paVerifiesBinaryConsequence : (𝗣𝗔 : ArithmeticTheory) ⊢ verifyBinaryConsequence := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [verifyBinaryConsequence,models_iff,(Program.impl _).spec.iff]
  intro i K
  change (𝗣𝗔 : ArithmeticTheory).Proof (conseqProofP.eval ⟪i,K⟫) (conseqTargetP.eval ⟪i,K⟫)
  rw [conseqTargetP_exact]
  exact (proof_empty _ _).mp (conseqProofP_checked i K)

end
end PropSnd.NumeralRule.NativeD2Literal
