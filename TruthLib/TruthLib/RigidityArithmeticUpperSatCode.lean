import TruthLib.RigidityArithmeticUpperSatRec

/-! Paired native code recursion for the internally iterated block reader. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def readerPair (a : M) : M :=
  makeReader ⌜baseReader⌝ ⌜sigmaGuard⌝ ⌜piGuardNeg⌝ a

noncomputable def sigmaReaderCode (a : M) : M := π₁ (readerPair a)
noncomputable def piReaderCode (a : M) : M := π₂ (readerPair a)

@[simp] theorem sigmaReader_zero : sigmaReaderCode (0:M) = ⌜baseReader⌝ := by
  simp only [sigmaReaderCode,readerPair,makeReader_zero,pi₁_pair]
@[simp] theorem piReader_zero : piReaderCode (0:M) = ⌜baseReader⌝ := by
  simp only [piReaderCode,readerPair,makeReader_zero,pi₂_pair]
@[simp] theorem sigmaReader_succ (a : M) :
    sigmaReaderCode (a+1) = sigmaStep ⌜sigmaGuard⌝ (piReaderCode a) := by
  simp only [sigmaReaderCode,piReaderCode,readerPair,makeReader_succ,pi₁_pair]
@[simp] theorem piReader_succ (a : M) :
    piReaderCode (a+1) = piStep ⌜piGuardNeg⌝ (sigmaReaderCode a) := by
  simp only [sigmaReaderCode,piReaderCode,readerPair,makeReader_succ,pi₂_pair]

theorem reader_wellFormed (a : M) :
    IsSemiformula ℒₒᵣ (3:M) (sigmaReaderCode a) ∧ IsSemiformula ℒₒᵣ 3 (piReaderCode a) := by
  exact makeReader_wellFormed a
    (Sentence.quote_isSemiformula (V := M) baseReader)
    (Sentence.quote_isSemiformula (V := M) sigmaGuard)
    (Sentence.quote_isSemiformula (V := M) piGuardNeg)

end TruthLib.RigidityArithmeticUpper.SatBlock
