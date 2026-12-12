import PropSnd.NumeralRule.NativeLobSideSplicePR

/-! PA checker targets of the four unboxed proof inputs and the final
Löb derivation. These are independent of any supplied proof code. -/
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

def d2TargetP (base : Semisentence ℒₒᵣ 2) (p q : Program) : Program :=
  .call encodeFormulaP (.imp (boxAt base (.imp p q)) (.imp (boxAt base p) (boxAt base q)))

theorem d2TargetP_exact (base : Semisentence ℒₒᵣ 2) (p q : Program) (i K : V) :
    (d2TargetP base p q).eval ⟪i,K⟫ =
      encodeFormula (d2Sentence base i K (p.eval ⟪i,K⟫) (q.eval ⟪i,K⟫)) := by
  simp only [d2TargetP,d2Sentence,Program.eval_call,encodeFormulaP_exact,interp_imp,boxAt_eval]

def dLTarget : Program :=
  let B := vectorNamedProvability
  let L := opaqueDiagP B
  d2TargetP B L (.imp (boxAt B L) botP)

def dXTarget : Program :=
  let B := vectorNamedProvability
  d2TargetP B (boxAt B (opaqueDiagP B)) botP

def dRTarget : Program :=
  let B := vectorNamedProvability
  d2TargetP B (.imp (boxAt B botP) botP) (opaqueDiagP B)

def d3Target : Program :=
  let B := vectorNamedProvability
  let X := boxAt B (opaqueDiagP B)
  .call encodeFormulaP (.imp X (boxAt B X))

def lobTarget : Program :=
  let B := vectorNamedProvability
  let Y := boxAt B botP
  .call encodeFormulaP (.imp (boxAt B (.imp Y botP)) Y)

attribute [local irreducible] encodeFormulaP opaqueDiagP vectorNamedProvability boxAt d2TargetP

theorem dLTarget_exact (i K : V) :
    let B := vectorNamedProvability
    let L := opaqueDiag B i K
    dLTarget.eval ⟪i,K⟫ =
      encodeFormula (d2Sentence B i K L (imp (Internal.atCode B i K L) botCode)) := by
  simp only [dLTarget,d2TargetP_exact,boxAt_eval,interp_imp,opaqueDiagP_exact,botP_eval]

theorem dXTarget_exact (i K : V) :
    let B := vectorNamedProvability
    let L := opaqueDiag B i K
    dXTarget.eval ⟪i,K⟫ =
      encodeFormula (d2Sentence B i K (Internal.atCode B i K L) botCode) := by
  simp only [dXTarget,d2TargetP_exact,boxAt_eval,opaqueDiagP_exact,botP_eval]

theorem dRTarget_exact (i K : V) :
    let B := vectorNamedProvability
    let L := opaqueDiag B i K
    dRTarget.eval ⟪i,K⟫ =
      encodeFormula (d2Sentence B i K (imp (Internal.atCode B i K botCode) botCode) L) := by
  simp only [dRTarget,d2TargetP_exact,boxAt_eval,interp_imp,opaqueDiagP_exact,botP_eval]

theorem d3Target_exact (i K : V) :
    let B := vectorNamedProvability
    let R := Internal.atCode B i K
    let L := opaqueDiag B i K
    d3Target.eval ⟪i,K⟫ = encodeFormula (imp (R L) (R (R L))) := by
  simp only [d3Target,Program.eval_call,encodeFormulaP_exact,boxAt_eval,interp_imp,opaqueDiagP_exact]

theorem lobTarget_exact (i K : V) :
    let R := Internal.atCode vectorNamedProvability i K
    let b := (botCode : V)
    lobTarget.eval ⟪i,K⟫ = encodeFormula (imp (R (imp (R b) b)) (R b)) := by
  simp only [lobTarget,Program.eval_call,encodeFormulaP_exact,boxAt_eval,interp_imp,botP_eval]

def checks (d t : Program) : Semisentence ℒₒᵣ 1 :=
  “x. ∃ y z, !(d.graph) y x ∧ !(t.graph) z x ∧ !((𝗣𝗔 : ArithmeticTheory).proof).sigma y z”

theorem checks_models (d t : Program) (x : V) :
    Semiformula.Evalbm V ![x] (checks d t) ↔ Proof 0 (d.eval x) (t.eval x) := by
  simp [checks,(Program.impl _).spec.iff,proof_empty]

def conditionalVerification (dL dX dR d3 out : Program) : Sentence ℒₒᵣ :=
  “∀ x, !(checks dL dLTarget) x → !(checks dX dXTarget) x → !(checks dR dRTarget) x →
    !(checks d3 d3Target) x → !(checks out lobTarget) x”

attribute [local irreducible] checks dLTarget dXTarget dRTarget d3Target lobTarget

theorem pa_conditionalVerification (dL dX dR d3 out : Program)
    (h : ∀ {M : Type} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔] (x : M),
      Proof 0 (dL.eval x) (dLTarget.eval x) → Proof 0 (dX.eval x) (dXTarget.eval x) →
      Proof 0 (dR.eval x) (dRTarget.eval x) → Proof 0 (d3.eval x) (d3Target.eval x) →
      Proof 0 (out.eval x) (lobTarget.eval x)) :
    (𝗣𝗔 : ArithmeticTheory) ⊢ conditionalVerification dL dX dR d3 out := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  have e (x : M) : (fun j => FirstOrder.Semiterm.val (standardModel M) ![x] Empty.elim
      (![(#0 : ClosedSemiterm ℒₒᵣ 1)] j)) = ![x] := by
    funext j; fin_cases j; rfl
  simpa [conditionalVerification,models_iff,e,checks_models] using (fun x : M => h x)

end
end PropSnd.NumeralRule.NativeD1Wire
