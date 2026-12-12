import PropSnd.NumeralRule.NativeD1FamilyRank
import PropSnd.NumeralRule.NativeD1LobFacts
import PropSnd.NumeralRule.NativeLobFourCodes

/-! Genuine boxed proof producers for the two D1 applications, followed
by the native Löb composition. The remaining certificate obligations are
three indicated instances of D2 and one instance of D3, all for the
original same-rank predicate and the same opaque diagonal. -/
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
open NativeLobOpaqueDiagonal PositiveHistory NativeD1LobFacts

def sameInput : Program := .pair (.fst .arg) (.pair (.snd .arg) .arg)

def sameBox (w : Wire) (h : IsTheoremFamily w) := Program.call (familyRankP w h) sameInput
def sameTarget (w : Wire) (h : IsTheoremFamily w) := Program.call (familyRankTarget w h) sameInput

attribute [local irreducible] vectorNamedProvability opaqueDiag lobL lobR familyRankP familyRankTarget

theorem sameBox_checked (w : Wire) (h : IsTheoremFamily w) (i K : V) :
    let t := encodeFormula (Internal.atCode vectorNamedProvability i K (w.value.eval ⟪i,K⟫))
    Proof 0 ((sameBox w h).eval ⟪i,K⟫) t ∧ (sameTarget w h).eval ⟪i,K⟫ = t := by
  have hh := familyRankP_checked w h i K i K
  simpa only [sameBox,sameTarget,sameInput,Program.eval_call,Program.eval_pair,Program.eval_fst,
    Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair] using hh

theorem paVerifiesSameBox (w : Wire) (h : IsTheoremFamily w) :
    (𝗣𝗔 : ArithmeticTheory) ⊢ verifiesOutputs (sameBox w h) (sameTarget w h) := by
  apply pa_outputs
  intro M _ _ x
  have hh := sameBox_checked w h (π₁ x) (π₂ x)
  rw [←pair_unpair x,hh.2]
  exact hh.1

def leftBoxP := sameBox (lobL vectorNamedProvability) left_family
def rightBoxP := sameBox (lobR vectorNamedProvability) right_family

theorem bothBoxes_primrec : Primrec (Native.run leftBoxP) ∧ Primrec (Native.run rightBoxP) :=
  ⟨Native.run_primrec _,Native.run_primrec _⟩

theorem bothBoxes_checked (i K : V) :
    let B := vectorNamedProvability
    let R := Internal.atCode B i K
    let L := opaqueDiag B i K
    let b := (botCode : V)
    Proof 0 (leftBoxP.eval ⟪i,K⟫) (encodeFormula (R (imp L (imp (R L) b)))) ∧
      Proof 0 (rightBoxP.eval ⟪i,K⟫) (encodeFormula (R (imp (imp (R b) b) L))) := by
  have hl := (sameBox_checked (lobL vectorNamedProvability) left_family i K).1
  have hr := (sameBox_checked (lobR vectorNamedProvability) right_family i K).1
  rw [lobL_exact] at hl
  rw [lobR_exact] at hr
  simpa only [leftBoxP,rightBoxP,botCode] using And.intro hl hr

theorem paVerifiesBothBoxes :
    ((𝗣𝗔 : ArithmeticTheory) ⊢ verifiesOutputs leftBoxP (sameTarget (lobL vectorNamedProvability) left_family)) ∧
    ((𝗣𝗔 : ArithmeticTheory) ⊢ verifiesOutputs rightBoxP (sameTarget (lobR vectorNamedProvability) right_family)) :=
  ⟨paVerifiesSameBox _ left_family,paVerifiesSameBox _ right_family⟩

def lobP (dL dX dR d3 : Program) : Program :=
  let B := vectorNamedProvability
  let a := sideRP B rightBoxP dR
  let b := sideLP B leftBoxP dL dX d3
  .call nativeLobTailP (.pair (.fst .arg) (.pair (.snd .arg) (.pair (opaqueDiagP B) (.pair a b))))

theorem lobP_primrec (dL dX dR d3 : Program) : Primrec (Native.run (lobP dL dX dR d3)) :=
  Native.run_primrec _

def FourInputs (dL dX dR d3 : Program) (i K : V) : Prop :=
  let B := vectorNamedProvability
  let R := Internal.atCode B i K
  let L := opaqueDiag B i K
  let b := (botCode : V)
  let ok := fun p v => Proof 0 (Program.eval p ⟪i,K⟫) (encodeFormula v)
  ok dL (d2Sentence B i K L (imp (R L) b)) ∧
    ok dX (d2Sentence B i K (R L) b) ∧
    ok dR (d2Sentence B i K (imp (R b) b) L) ∧
    ok d3 (imp (R L) (R (R L)))

attribute [local irreducible] rightBoxP leftBoxP sideLP sideRP nativeLobTailP opaqueDiagP

theorem lobP_checked (dL dX dR d3 : Program) (i K : V) (h : FourInputs dL dX dR d3 i K) :
    let R := Internal.atCode vectorNamedProvability i K
    let b := (botCode : V)
    Proof 0 ((lobP dL dX dR d3).eval ⟪i,K⟫)
      (encodeFormula (imp (R (imp (R b) b)) (R b))) := by
  obtain ⟨hd,hx,hr,h3⟩ := h
  obtain ⟨hL,hR⟩ := bothBoxes_checked i K
  have h1 := sideRP_checked vectorNamedProvability rightBoxP dR i K hR hr
  have h2 := sideLP_checked vectorNamedProvability leftBoxP dL dX d3 i K hL hd hx h3
  simp only [lobP,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,pi₁_pair,pi₂_pair,opaqueDiagP_exact]
  exact nativeLobTailP_checked (i:=i) (K:=K) (L:=opaqueDiag vectorNamedProvability i K) h1 h2

attribute [local irreducible] dLTarget dXTarget dRTarget d3Target lobTarget lobP

theorem paVerifiesLobGivenFour (dL dX dR d3 : Program) :
    (𝗣𝗔 : ArithmeticTheory) ⊢ conditionalVerification dL dX dR d3 (lobP dL dX dR d3) := by
  apply pa_conditionalVerification
  intro M _ _ x
  rw [←pair_unpair x,dLTarget_exact,dXTarget_exact,dRTarget_exact,d3Target_exact,lobTarget_exact]
  intro h1 h2 h3 h4
  exact lobP_checked dL dX dR d3 (π₁ x) (π₂ x) ⟨h1,h2,h3,h4⟩

end
end PropSnd.NumeralRule.NativeD1Wire
