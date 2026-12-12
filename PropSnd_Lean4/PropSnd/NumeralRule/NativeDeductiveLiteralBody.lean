import PropSnd.NumeralRule.NativeDeductiveShape
import PropSnd.NumeralRule.NativeLiteralVectorImp

namespace PropSnd.NumeralRule.NativeDeductive
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open NativeOpenDeduction NativeDeductionMonoShape NamedEncode WitnessVectorBase
open NativeProofNumeralSpecialize (SNum)
open private checkedState checkedNext from PropSnd.NumeralRule.NativeReplaceCell
open private encode_and from PropSnd.NumeralRule.NativeFixedFormulaQuote


def left (i K v w : V) := Internal.atCode vectorNamedProvability i (concat K v) w
def right (i K v w : V) := Internal.atCode vectorNamedProvability i K (Code.imp v w)

def atom (a : V) : Form V := ⟨encodeFormula a,by simpa using (encode_signed a).1⟩

theorem atom_iff (p q : V) : (atom p ⭤ atom q).val = encodeFormula (Code.iffCode p q) := by
  change Bootstrapping.iff ℒₒᵣ (encodeFormula p) (encodeFormula q) =
    encodeFormula (Code.and (Code.imp p q) (Code.imp q p))
  rw [encode_and,encode_imp,encode_imp,(encode_signed p).2.2,(encode_signed q).2.2]
  rfl

theorem rank_instance (i K w : V) : (rankPayload i K).subst ![SNum w] =
    atom (Internal.atCode vectorNamedProvability i K w) := by
  apply Bootstrapping.Semiformula.ext
  exact instantiate_encodeFormula 0 w (Internal.template vectorNamedProvability i K)

theorem instantiated_body (i K v w : V) :
    (deductionBody i K v).subst ![SNum (Code.imp v w),SNum w] =
      (NativeSentenceProofFold.sentF w ➝ NativeLiteralVectorImp.targetF v w ➝
        (atom (left i K v w) ⭤ atom (right i K v w))) := by
  have e (x : V) : SNum x = nu x := rfl
  change (((⌜SG⌝ : F V 1).subst ![Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ) (1:Fin 2)]) ➝
    ((⌜IG⌝ : F V 3).subst ![Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ) 0,(SNum v).bShift.bShift,Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ) 1]) ➝
    ((rankPayload i (concat K v)).subst ![Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ) 1] ⭤
      (rankPayload i K).subst ![Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ) 0])).subst ![SNum (Code.imp v w),SNum w] = _
  simp only [LogicalConnective.iff,Bootstrapping.Semiformula.substs_imp,Bootstrapping.Semiformula.substs_and]
  have B (x : V) : (SNum x).bShift.bShift.subst ![SNum (Code.imp v w),SNum w] = SNum x := by
    simp [e]
  simp [Bootstrapping.Semiformula.substs_substs,B,rank_instance,left,right]
  exact ⟨rfl,rfl⟩

end
end PropSnd.NumeralRule.NativeDeductive

