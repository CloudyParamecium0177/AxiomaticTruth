import PropSnd.NumeralRule.NativeD3Iteration
import PropSnd.NumeralRule.NativeD2Consequence

/-! Unconditional checker certificates for the selected opaque L and
its same-rank positive introspection. -/
namespace PropSnd.NumeralRule.NativeD3PR
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram NativeDeductive
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open WitnessVectorBase NativeLobOpaqueDiagonal NamedEncode PositiveHistory
open NativeD2Literal (liftP lift_checked)
open NativeD1Wire (verifiesOutputs pa_outputs d3Target d3Target_exact)

theorem lift_ok (i K : V) : LiftOK liftP i K :=
  lift_checked i K (name 2) (name 1) (name 0)

def proofP := opaqueP liftP
def universalP := openProofP liftP

theorem universalP_checked (i K : V) :
    Proof 0 (universalP.eval ⟪i,K⟫) (d3Open i K).val :=
  openProofP_checked liftP i K (fun j => lift_ok j K)

theorem proofP_primrec : Primrec (Native.run proofP) := Native.run_primrec _

attribute [local irreducible] vectorNamedProvability opaqueDiag liftP

theorem proofP_checked (i K : V) :
    let L := opaqueDiag vectorNamedProvability i K
    let R := Internal.atCode vectorNamedProvability i K
    Proof 0 (proofP.eval ⟪i,K⟫) (encodeFormula (Code.imp (R L) (R (R L)))) :=
  opaqueP_checked liftP i K (fun j => lift_ok j K)

theorem paVerifiesOpenD3 :
    (𝗣𝗔 : ArithmeticTheory) ⊢ verifiesOutputs universalP openTargetP := by
  apply pa_outputs
  intro M _ _ x
  rw [←pair_unpair x,openTargetP_exact]
  exact universalP_checked _ _

theorem paVerifiesOpaqueD3 :
    (𝗣𝗔 : ArithmeticTheory) ⊢ verifiesOutputs proofP d3Target := by
  apply pa_outputs
  intro M _ _ x
  rw [←pair_unpair x,d3Target_exact]
  exact proofP_checked _ _

end
end PropSnd.NumeralRule.NativeD3PR
