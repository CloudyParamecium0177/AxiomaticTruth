import PropSnd.NumeralRule.NativeUniversalElimPR
import PropSnd.NumeralRule.NativeOpenFormulaProgram
import PropSnd.NumeralRule.NativeProofNumeralSpecialize
import Foundation.FirstOrder.Bootstrapping.Syntax.Proof.Coding

namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic NativeOpen NativeProofNumeralSpecialize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def reflexiveMatrix : Semisentence ℒₒᵣ 1 := “x. x = x”
private def reflexiveSentence : Sentence ℒₒᵣ := ∀' reflexiveMatrix

private theorem PA_reflexiveSentence : (𝗣𝗔 : ArithmeticTheory) ⊢ reflexiveSentence := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [reflexiveSentence,reflexiveMatrix,models_iff]

private def matrixNat : ℕ := ⌜reflexiveMatrix⌝
private def reflProofNat : ℕ := ⌜PA_reflexiveSentence.get⌝

private theorem quoteMatrix : (↑matrixNat : V) = ⌜reflexiveMatrix⌝ :=
  FirstOrder.Sentence.coe_quote_eq_quote _

private theorem quoteMatrixWF : IsSemiformula ℒₒᵣ 1 (↑matrixNat : V) := by
  rw [quoteMatrix]
  simp

private theorem quoteReflexivity : Proof 0 (↑reflProofNat : V) (qqAll (↑matrixNat : V)) := by
  have H := proof_of_quote_proof (V:=V) PA_reflexiveSentence.get
  have E : (⌜reflexiveSentence⌝ : V) = qqAll (↑matrixNat : V) := by
    rw [quoteMatrix,reflexiveSentence]
    change (⌜∀' reflexiveMatrix⌝ : Bootstrapping.Formula V ℒₒᵣ).val = _
    simp [FirstOrder.Sentence.quote_eq]
  have Hd : (↑reflProofNat : V) = (⌜PA_reflexiveSentence.get⌝ : V) :=
    coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ) PA_reflexiveSentence.get
  rw [proof_empty,←E,Hd]
  exact H

/-- For any internally coded (possibly open) native term t, output a
checker-valid PA proof of its literal reflexivity formula. -/
def termReflexivityProgram : Program :=
  .call universalElimProgram (.pair (.constant reflProofNat)
    (.pair (.constant matrixNat) (.pair .arg (.call substs1P (.pair .arg (.constant matrixNat))))))

theorem termReflexivityProgram_primrec : Primrec (Native.run termReflexivityProgram) :=
  Native.run_primrec _

private theorem reflInstance {t : V} (ht : IsTerm ℒₒᵣ t) :
    substs1 ℒₒᵣ t (↑matrixNat : V) = qqEQ t t := by
  rw [quoteMatrix]
  let T : Bootstrapping.Term V ℒₒᵣ := ⟨t,by simpa using ht⟩
  change (((⌜reflexiveMatrix⌝ : Bootstrapping.Semiformula V ℒₒᵣ 1).subst ![T])).val = _
  simp [reflexiveMatrix,T,qqEQ]

attribute [local irreducible] universalElimProgram reflProofNat matrixNat in
theorem termReflexivityProgram_checked {t : V} (ht : IsTerm ℒₒᵣ t) :
    Proof 0 (termReflexivityProgram.eval t) (qqEQ t t) := by
  let m : V := ↑matrixNat
  have hm : IsSemiformula ℒₒᵣ 1 m := quoteMatrixWF
  have H := universalElimCode_ok hm ht (reflInstance ht).symm (quoteReflexivity (V:=V))
  have E : termReflexivityProgram.eval t = universalElimCode m t (qqEQ t t) (↑reflProofNat : V) := by
    simp only [termReflexivityProgram,universalElimCode,Program.eval_call,Program.eval_pair,
      Program.eval_constant,Program.eval_arg,substs1P_exact ht hm,reflInstance ht,m]
  rw [E]
  exact H

end
end PropSnd.NumeralRule.FinitePAProof
