import PropSnd.NumeralRule.NativeNegativeLiteral
import PropSnd.NumeralRule.Parity

/-! The exact consistency instance used in Paper IV, with the old
named code as argument of the next rank. No truth predicate is needed. -/
namespace PropSnd.NumeralRule.NativeNegative
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code FinitePAProof WitnessVectorBase NamedEncode
open NativeStepProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4500
set_option maxHeartbeats 1200000

private def omegaArg : Program :=
  .pair (.fst .arg) (.pair (.snd .arg) (.neg (.eqn .zero .zero)))

private theorem omegaArg_eval (i D : V) :
    omegaArg.eval ⟪i,D⟫ = ⟪i,D,Code.neg (Code.eqn 0 0)⟫ := by simp [omegaArg]

def omegaProofP : Program := .call gen omegaArg
def omegaTargetP : Program := .call (stepTargetProgram vectorNamedProvability) omegaArg

theorem omegaProofP_primrec : Primrec (Native.run omegaProofP) := Native.run_primrec _

theorem omegaTargetP_exact (i D : V) :
    omegaTargetP.eval ⟪i,D⟫ =
      encodeFormula (Code.imp (Code.neg (Parity.q vectorNamedProvability D i))
        (Internal.atCode vectorNamedProvability (i+1) D (Code.neg (Parity.q vectorNamedProvability D i)))) := by
  rw [omegaTargetP,Program.eval_call,omegaArg_eval,stepTargetProgram_exact,
    Parity.q_exact,FreeGenerator.atCode_eq]

attribute [local irreducible] gen in
theorem omega_checked (i D : V) :
    Proof 0 (omegaProofP.eval ⟪i,D⟫)
      (encodeFormula (Code.imp (Code.neg (Parity.q vectorNamedProvability D i))
        (Internal.atCode vectorNamedProvability (i+1) D (Code.neg (Parity.q vectorNamedProvability D i))))) := by
  rw [←omegaTargetP_exact,omegaProofP,omegaTargetP,Program.eval_call,Program.eval_call,omegaArg_eval]
  exact gen_checked i D _ (sentNeg _ sentZeroEq)

def omegaVerification : Sentence ℒₒᵣ :=
  “∀ i D t, !pairDef t i D → ∃ d f, !omegaProofP.graph d t ∧ !omegaTargetP.graph f t ∧
    !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

attribute [local irreducible] omegaProofP omegaTargetP in
theorem paVerifiesOmega : (𝗣𝗔 : ArithmeticTheory) ⊢ omegaVerification := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [omegaVerification,models_iff,(Program.impl _).spec.iff]
  intro i D
  change (𝗣𝗔 : ArithmeticTheory).Proof (omegaProofP.eval ⟪i,D⟫) (omegaTargetP.eval ⟪i,D⟫)
  rw [omegaTargetP_exact]
  exact (proof_empty _ _).mp (omega_checked i D)

end
end PropSnd.NumeralRule.NativeNegative
