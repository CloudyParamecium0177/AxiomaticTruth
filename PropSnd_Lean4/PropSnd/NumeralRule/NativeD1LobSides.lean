import PropSnd.NumeralRule.NativeD1BoxFamilies

/-! The two *distinct* old formulas to which the diagonal Löb proof
actually applies D1. Merely boxing the biconditional is not enough. -/
namespace PropSnd.NumeralRule.NativeD1Wire
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Definability NativeFixedNormalize FinitePAProof NativeSeedFour
open NativeOpaqueCircuit (Circuit seedFive seedFive_checked)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 700000
set_option maxRecDepth 3500

open private reindex from PropSnd.NumeralRule.NativeGroundBoxSeed
open private checkedState checkedNext from PropSnd.NumeralRule.NativeSentenceProofFold

open NamedEncode PropSnd.Arithmetic.Code PropSnd.Witness WitnessVectorBase
open NativeLobOpaqueDiagonal

def botW : Wire := negW (comp zeroW zeroW (circuit (Circuit.left.eqCode Circuit.right)))

def lobL (base : Semisentence ℒₒᵣ 2) :=
  impW (diagW base) (impW (atW base (diagW base)) botW)

def lobR (base : Semisentence ℒₒᵣ 2) :=
  impW (impW (atW base botW) botW) (diagW base)

theorem botW_exact (i K : V) :
    botW.value.eval ⟪i,K⟫ = Code.neg (Code.eqn 0 0) := by
  rw [botW,negW_exact,comp_eval,circuit_val,zeroW_exact]
  simp [Circuit.eqCode,Circuit.program,Code.eqn,Program.tag]

theorem lobL_exact (base : Semisentence ℒₒᵣ 2) (i K : V) :
    let b := Code.neg (Code.eqn (0:V) 0)
    let L := opaqueDiag base i K
    (lobL base).value.eval ⟪i,K⟫ = imp L (imp (Internal.atCode base i K L) b) := by
  dsimp only
  rw [lobL,impW_exact,impW_exact,atW_exact,diagW_exact,botW_exact]

theorem lobR_exact (base : Semisentence ℒₒᵣ 2) (i K : V) :
    let b := Code.neg (Code.eqn (0:V) 0)
    let L := opaqueDiag base i K
    (lobR base).value.eval ⟪i,K⟫ = imp (imp (Internal.atCode base i K b) b) L := by
  dsimp only
  rw [lobR,impW_exact,impW_exact,atW_exact,diagW_exact,botW_exact]

attribute [local irreducible] lobL lobR opaqueDiag

theorem lobL_sent (base : Semisentence ℒₒᵣ 2) (i K : V) :
    Sent ((lobL base).value.eval ⟪i,K⟫) := by
  rw [lobL_exact]
  exact sentImp _ _ (opaqueDiag_sent base i K)
    (sentImp _ _ (Internal.sent_atCode _ _ _ _) (sentNeg _ sentZeroEq))

theorem lobR_sent (base : Semisentence ℒₒᵣ 2) (i K : V) :
    Sent ((lobR base).value.eval ⟪i,K⟫) := by
  rw [lobR_exact]
  exact sentImp _ _ (sentImp _ _ (Internal.sent_atCode _ _ _ _) (sentNeg _ sentZeroEq))
    (opaqueDiag_sent base i K)

end
end PropSnd.NumeralRule.NativeD1Wire
