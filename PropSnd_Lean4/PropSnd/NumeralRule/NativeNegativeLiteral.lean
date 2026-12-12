import PropSnd.NumeralRule.NativeNegativeIteration
import PropSnd.NumeralRule.NativeStepProgram
import PropSnd.NumeralRule.NativeDeductionMonoSpecialize
import PropSnd.NumeralRule.NativeNegAtProofPR
import PropSnd.NumeralRule.NativeReplaceFormula

/-! Specialize STEP at the input sentence code and the *old named code*
for its negated rank assertion. Both guards are discharged by native PA
proof programs. The resulting target is the existing STEP verifier's
literal target, not a normalized replacement. -/
namespace PropSnd.NumeralRule.NativeNegative
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof WitnessVectorBase NamedEncode
open NativeDeductive (F Form SG nu)
open NativeDeductionMonoShape (rankPayload)
open NativeDeductionMonoSpecialize (specializeTwoP specializeTwoP_exact)
open NativeProofNumeralSpecialize (SNum)
open NativeD1Wire (mp negAtGraph negAtProofP negAtProofP_checked)
open NativeD2Literal (R R_exact)
open NativeReplaceFormula (absoluteSentProof absoluteSent_checked)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open private checkedState checkedNext from PropSnd.NumeralRule.NativeSentenceProofFold
open private numP numP_exact from PropSnd.NumeralRule.NativeOpaqueCircuitProof

private def conclusionF (i K w z : V) : Form V :=
  ∼(R i K (SNum w)) ➝ R (i+1) K (SNum z)

private def graphF (i K w z : V) : Form V :=
  (⌜negAtGraph⌝ : F V 4).subst ![SNum z,SNum i,SNum K,SNum w]

private theorem instanceF (i K w z : V) :
    (bodyF i K).subst ![SNum z,SNum w] =
      (⌜SG⌝ : F V 1).subst ![SNum w] ➝ graphF i K w z ➝ conclusionF i K w z := by
  have e (x : V) : SNum x = nu x := rfl
  simp [bodyF,nHole,graphF,conclusionF,R,PositiveHistory.d3RankPred,rankPayload,
    Bootstrapping.Semiformula.substs_substs,e]

private theorem stepNeg (p : V) :
    encodeFormula (Code.neg p) = neg ℒₒᵣ (encodeFormula p) := by
  rw [←(encode_signed p).2.2]
  simp [encodeFormula,formulaPair_neg]

private theorem literalTarget (i K w : V) :
    (NativeStepProgram.stepTargetProgram vectorNamedProvability).eval ⟪i,K,w⟫ =
      (conclusionF i K w (Code.neg (Internal.atCode vectorNamedProvability i K w))).val := by
  simp only [NativeStepProgram.stepTargetProgram_exact,conclusionF,
    Bootstrapping.Semiformula.imp_def,Bootstrapping.Semiformula.val_or,
    Bootstrapping.Semiformula.val_neg,R_exact,encode_imp,(encode_signed _).2.2,stepNeg]

def gen : Program :=
  let i := Program.fst .arg
  let K := Program.fst (.snd .arg)
  let w := Program.snd (.snd .arg)
  let z := Program.neg (Internal.atProgram vectorNamedProvability)
  let st := Program.pair (.call proofP (.pair i K)) (.call target (.pair i K))
  let s := Program.call specializeTwoP (.pair st (.pair (numP w) (numP z)))
  .fst (mp (mp s (.call absoluteSentProof w)) negAtProofP)

theorem gen_primrec : Primrec (Native.run gen) := Native.run_primrec _

attribute [local irreducible] specializeTwoP mpState proofP target absoluteSentProof negAtProofP
  vectorNamedProvability negAtGraph in
theorem gen_checked (i K w : V) (hw : Code.Sent w) :
    Proof 0 (gen.eval ⟪i,K,w⟫)
      ((NativeStepProgram.stepTargetProgram vectorNamedProvability).eval ⟪i,K,w⟫) := by
  let z := Code.neg (Internal.atCode vectorNamedProvability i K w)
  let A := (⌜SG⌝ : F V 1).subst ![SNum w]
  let B := graphF i K w z
  let C := conclusionF i K w z
  have hs := specializeTwoP_exact (proofP.eval ⟪i,K⟫) (bodyF i K) (SNum w) (SNum z)
    (proofP_checked i K)
  have e := hs.1
  rw [instanceF] at e
  have h₁ := checkedState (p:=A) (q:=B ➝ C) hs.2 e (absoluteSent_checked w hw).1
  have h₂ := checkedNext (p:=B) (q:=C) h₁ (negAtProofP_checked i K w)
  rw [literalTarget]
  simp only [gen,mp,Program.eval_call,Program.eval_pair,Program.eval_arg,Program.eval_fst,
    Program.eval_snd,pi₁_pair,pi₂_pair,target_exact,numP_exact,Code.interp_neg,Internal.eval_atProgram]
  exact h₂.1

theorem paVerifiesStep :
    (𝗣𝗔 : ArithmeticTheory) ⊢ NativeStepProgram.stepVerification vectorNamedProvability gen := by
  apply NativeStepProgram.paVerifiesStep_of_checker
  intro M _ _ i K w hw
  exact (proof_empty _ _).mp (gen_checked i K w hw)

end
end PropSnd.NumeralRule.NativeNegative
