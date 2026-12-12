import PropSnd.NumeralRule.NativeDeductionMonoSuccessor
import PropSnd.NumeralRule.NativeMonoZeroProof
import PropSnd.NumeralRule.NativeMonoLiteral

namespace PropSnd.NumeralRule.NativeListMonotonicity
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeDeductionRangeMonotone NativeDeductionMonoSuccessor
open NativeMonoZeroProof NativeMonoIteration
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Input ⟪i,K,v⟫; outputs an actual native checker proof whose quantified body
uses the same witness formula and the literal internal append of v to K. -/
def proofP : Program := iterate zeroProofP monoSuccessorP

theorem proofP_primrec : Primrec (Native.run proofP) := Native.run_primrec _

theorem proofP_checked (i K v : V) :
    Proof 0 (proofP.eval ⟪i,K,v⟫) (monoTarget i K (concat K v)) :=
  iterate_checked zeroProofP monoSuccessorP K v (zeroProofP_checked K v)
    (fun j d => monoSuccessorP_checked j K v d) i

def verification : Sentence ℒₒᵣ :=
  “∀ i K v, ∃ e b d f, !pairDef b K v ∧ !pairDef e i b ∧
    !proofP.graph d e ∧ !target.graph f e ∧ !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

attribute [local irreducible] proofP target in
theorem paVerifies : (𝗣𝗔 : ArithmeticTheory) ⊢ verification := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [verification,models_iff,(Program.impl _).spec.iff]
  intro i K v
  change (𝗣𝗔 : ArithmeticTheory).Proof (proofP.eval ⟪i,K,v⟫) (target.eval ⟪i,K,v⟫)
  rw [target_exact]
  exact (proof_empty _ _).mp (proofP_checked i K v)


def literalState : Program :=
  let t := Program.fst .arg
  let w := Program.snd .arg
  .call NativeMonoLiteral.instanceState (.pair t (.pair w (.call proofP t)))

def literalProof : Program := .fst literalState

theorem literalProof_checked (i K v w : V) :
    Proof 0 (literalProof.eval ⟪⟪i,K,v⟫,w⟫)
      (NamedEncode.encodeFormula (Code.imp (Internal.atCode WitnessVectorBase.vectorNamedProvability i K w)
        (Internal.atCode WitnessVectorBase.vectorNamedProvability i (concat K v) w))) := by
  simpa only [literalProof,literalState,Program.eval_fst,Program.eval_snd,Program.eval_pair,
    Program.eval_call,Program.eval_arg,pi₁_pair,pi₂_pair] using
    NativeMonoLiteral.instanceState_checked i K v w _ (proofP_checked i K v)


def literalVerification : Sentence ℒₒᵣ :=
  “∀ i K v w, ∃ a e b d f, !pairDef b K v ∧ !pairDef e i b ∧ !pairDef a e w ∧
    !literalProof.graph d a ∧ !(NativeMonoLiteral.literalTarget.graph) f a ∧
    !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

attribute [local irreducible] literalProof NativeMonoLiteral.literalTarget in
theorem paVerifiesLiteral : (𝗣𝗔 : ArithmeticTheory) ⊢ literalVerification := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [literalVerification,models_iff,(Program.impl _).spec.iff]
  intro i K v w
  change (𝗣𝗔 : ArithmeticTheory).Proof (literalProof.eval ⟪⟪i,K,v⟫,w⟫)
    (NativeMonoLiteral.literalTarget.eval ⟪⟪i,K,v⟫,w⟫)
  rw [NativeMonoLiteral.literalTarget_exact]
  exact (proof_empty _ _).mp (literalProof_checked i K v w)

#print axioms paVerifiesLiteral

#print axioms literalProof_checked

#print axioms proofP_primrec
#print axioms proofP_checked
#print axioms paVerifies
end
end PropSnd.NumeralRule.NativeListMonotonicity
