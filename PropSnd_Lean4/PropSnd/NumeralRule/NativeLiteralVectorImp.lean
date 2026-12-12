import PropSnd.NumeralRule.NativeLiteralVectorImpSeed

namespace PropSnd.NumeralRule.NativeLiteralVectorImp
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Definability NativeProofNumeralSpecialize FinitePAProof
open PositiveHistory
open NativeFixedNormalize (normalFormula normalFormula_eval)
open PropSnd.Arithmetic.Code (interp_neg interp_conj)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500


open private useMP from PropSnd.NumeralRule.NativeLiteralPairProof
open private useMP_checked useMP_next from PropSnd.NumeralRule.NativeLiteralAdjoinProof
open private seed from PropSnd.NumeralRule.NativeLiteralVectorImpSeed

attribute [local irreducible] seed binderFold mpState vectorImpCoefficient
  vectorImpCoeffFormulaNat vectorImpCoeffProofNat NativeLiteralMulAddGraph.mulAddProof
  NativeLiteralPairProof.pairProof


theorem impState_checked (p q : V) :
    Proof 0 (π₁ (impState.eval ⟪p,q⟫)) (targetF p q).val ∧
      π₂ (impState.eval ⟪p,q⟫) = (targetF p q).val := by
  let c := Code.neg q
  let d := ⟪p,c⟫
  let e := Code.and p c
  have h := seed_checked p q
  dsimp only at h
  have hi : π₂ (seed.eval ⟪p,q⟫) = (NativeLiteralMulAddGraph.targetF q 4 1 ➝
      NativeLiteralPairProof.targetF p c ➝ NativeLiteralMulAddGraph.targetF d 4 2 ➝
      NativeLiteralMulAddGraph.targetF e 4 1 ➝ targetF p q).val :=
    h.2.trans (congrArg (fun f : Bootstrapping.Semiformula V ℒₒᵣ 0 => f.val) (coeff_exact p q))
  have hc := NativeLiteralMulAddGraph.mulAddProof_checked q (4:V) 1
  have hd := NativeLiteralPairProof.pairProof_checked p c
  have he := NativeLiteralMulAddGraph.mulAddProof_checked d (4:V) 2
  have hz := NativeLiteralMulAddGraph.mulAddProof_checked e (4:V) 1
  rw [state_eval]
  exact useMP_next (useMP_next (useMP_next (useMP_checked h.1 hi hc) hd) he) hz

theorem impProof_checked (p q : V) :
    Proof 0 (impProof.eval ⟪p,q⟫) (targetF p q).val := by
  rw [impProof,Program.eval_fst]
  exact (impState_checked p q).1

theorem impTarget_exact (p q : V) :
    impTarget.eval ⟪p,q⟫ = (targetF p q).val := by
  rw [impTarget,Program.eval_snd]
  exact (impState_checked p q).2

/-- PA itself verifies the output of the fixed primitive-recursive program against
the actual premise-free native checker, for every internally coded input. -/
def impVerification : Sentence ℒₒᵣ :=
  “∀ p q, ∃ t d f, !pairDef t p q ∧ !impProof.graph d t ∧ !impTarget.graph f t ∧
    !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

attribute [local irreducible] impState impProof impTarget in
theorem paVerifiesVectorImpGraph : (𝗣𝗔 : ArithmeticTheory) ⊢ impVerification := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [impVerification,models_iff,(Program.impl _).spec.iff,impTarget_exact]
  intro p q
  exact (proof_empty _ _).mp (impProof_checked p q)

end
end PropSnd.NumeralRule.NativeLiteralVectorImp
