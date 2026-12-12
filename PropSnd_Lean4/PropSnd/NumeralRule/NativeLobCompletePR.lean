import PropSnd.NumeralRule.NativeLobFromFourPR
import PropSnd.NumeralRule.NativeD3Positive
import PropSnd.NumeralRule.NativeD2Literal

/-! The exact second formula in Paper IV's proof-code lemma. Each input
rank and premise code is arbitrary in the PA model. No external truth
predicate or proof-existence hypothesis enters the resulting theorem. -/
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

open NativeLobOpaqueDiagonal WitnessVectorBase NamedEncode PropSnd.Arithmetic.Code

def d2PairP (p q : Program) : Program :=
  .call NativeD2Literal.proofP (.pair (.fst .arg) (.pair (.snd .arg) (.pair p q)))

attribute [local irreducible] NativeD2Literal.proofP vectorNamedProvability in
theorem d2PairP_checked (p q : Program) (i K x y : V)
    (ep : p.eval ⟪i,K⟫ = x) (eq : q.eval ⟪i,K⟫ = y) (hp : Sent x) (hq : Sent y) :
    Proof 0 ((d2PairP p q).eval ⟪i,K⟫)
      (encodeFormula (d2Sentence vectorNamedProvability i K x y)) := by
  simp only [d2PairP,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,pi₁_pair,pi₂_pair,ep,eq]
  exact NativeD2Literal.proof_checked i K x y hp hq

def leftD2 : Program :=
  let B := vectorNamedProvability
  let L := opaqueDiagP B
  d2PairP L (.imp (boxAt B L) botP)
def crossD2 : Program :=
  let B := vectorNamedProvability
  d2PairP (boxAt B (opaqueDiagP B)) botP
def rightD2 : Program :=
  let B := vectorNamedProvability
  d2PairP (.imp (boxAt B botP) botP) (opaqueDiagP B)

def fullLobP := lobP leftD2 crossD2 rightD2 NativeD3PR.proofP

theorem fullLobP_primrec : Primrec (Native.run fullLobP) := Native.run_primrec _

attribute [local irreducible] vectorNamedProvability opaqueDiag opaqueDiagP boxAt botP
  NativeD3PR.proofP d2PairP lobP

theorem allFour_checked (i K : V) :
    FourInputs leftD2 crossD2 rightD2 NativeD3PR.proofP i K := by
  let B := vectorNamedProvability
  let L := opaqueDiag B i K
  let R := Internal.atCode B i K
  have hp : Sent L := opaqueDiag_sent B i K
  have hb : Sent (botCode : V) := sentNeg _ sentZeroEq
  have hs (p : V) : Sent (R p) := Internal.sent_atCode B i K p
  refine ⟨?_,?_,?_,NativeD3PR.proofP_checked i K⟩
  · unfold leftD2
    refine d2PairP_checked _ _ i K _ _ (opaqueDiagP_exact B i K) ?_ hp (sentImp _ _ (hs L) hb)
    rw [interp_imp,boxAt_eval,opaqueDiagP_exact,botP_eval]
  · unfold crossD2
    refine d2PairP_checked _ _ i K _ _ ?_ (botP_eval _) (hs L) hb
    rw [boxAt_eval,opaqueDiagP_exact]
  · unfold rightD2
    refine d2PairP_checked _ _ i K _ _ ?_ (opaqueDiagP_exact B i K)
      (sentImp _ _ (hs botCode) hb) hp
    rw [interp_imp,boxAt_eval,botP_eval]

theorem fullLobP_checked (i K : V) :
    let R := Internal.atCode vectorNamedProvability i K
    let b := (botCode : V)
    Proof 0 (fullLobP.eval ⟪i,K⟫)
      (encodeFormula (imp (R (imp (R b) b)) (R b))) :=
  lobP_checked _ _ _ _ i K (allFour_checked i K)

theorem paVerifiesFullLob :
    (𝗣𝗔 : ArithmeticTheory) ⊢ verifiesOutputs fullLobP lobTarget := by
  apply pa_outputs
  intro M _ _ x
  rw [←pair_unpair x,lobTarget_exact]
  exact fullLobP_checked _ _

/-- Same assertion with i and K quantified separately. The program
works for all K, so no well-formedness restriction is necessary. -/
def lobVerification : Sentence ℒₒᵣ :=
  “∀ i K, ∃ x d f, !pairDef x i K ∧ !fullLobP.graph d x ∧ !lobTarget.graph f x ∧
     !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

theorem lobTarget_primrec : Primrec (Native.run lobTarget) := Native.run_primrec _

theorem fullLobP_code (i K : V) :
    let R := Internal.atCode vectorNamedProvability i K
    let b := (botCode : V)
    (𝗣𝗔 : ArithmeticTheory).Proof (fullLobP.eval ⟪i,K⟫)
      (encodeFormula (imp (R (imp (R b) b)) (R b))) :=
  (proof_empty _ _).mp (fullLobP_checked i K)

attribute [local irreducible] fullLobP lobTarget in
theorem paVerifiesLob : (𝗣𝗔 : ArithmeticTheory) ⊢ lobVerification := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [lobVerification,models_iff,(Program.impl _).spec.iff]
  intro i K
  change (𝗣𝗔 : ArithmeticTheory).Proof (fullLobP.eval ⟪i,K⟫) (lobTarget.eval ⟪i,K⟫)
  rw [lobTarget_exact]
  exact fullLobP_code i K

end
end PropSnd.NumeralRule.NativeD1Wire
