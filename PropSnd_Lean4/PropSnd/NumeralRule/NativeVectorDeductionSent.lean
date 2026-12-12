import PropSnd.NumeralRule.NativeReplaceFormula
import PropSnd.NumeralRule.NativeVectorDeductionConcat

namespace PropSnd.NumeralRule.NativeVectorDeductionSent
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code NativeProofNumeralSpecialize FinitePAProof
open NativeFixedNormalize NativeVectorDeductionSeed NativeVectorDeductionConcat
open NativeReplaceFormula
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1500000

open private subst_closed_slots checkedState checkedNext from PropSnd.NumeralRule.NativeReplaceCell

private abbrev IG : Semisentence ℒₒᵣ 3 :=
  normalFormula (binaryApp (Program.imp (.fst .arg) (.snd .arg)))

def remainingImp : Semisentence ℒₒᵣ 5 :=
  “!IG #0 #3 #2 → (!N0 #1 #2 ↔ !N0 #4 #0)”

def remainingImpTarget (K v w : V) : F V 0 :=
  (⌜remainingImp⌝ : F V 5).subst ![SNum (Code.imp v w),SNum (concat K v),SNum w,SNum v,SNum K]

def state : Program :=
  let v := Program.fst (.snd .arg)
  let w := Program.snd (.snd .arg)
  let s := .call mpState (.pair (.call NativeVectorDeductionConcat.state .arg)
    (.call absoluteSentProof v))
  .call mpState (.pair s (.call absoluteSentProof w))

def proofP : Program := .fst state
def targetP : Program := .snd state

theorem proofP_primrec : Primrec (Native.run proofP) := Native.run_primrec _

private theorem literal (K v w : V) :
    NativeVectorDeductionConcat.remainingTarget K v w =
      (NativeSentenceProofFold.sentF v ➝ NativeSentenceProofFold.sentF w ➝ remainingImpTarget K v w) := by
  simp [NativeVectorDeductionConcat.remainingTarget,NativeVectorDeductionConcat.remaining,remainingImpTarget,
    remainingImp,NativeSentenceProofFold.sentF,Semiformula.imp_def]
  let t : Bootstrapping.SemitermVec V ℒₒᵣ 5 0 :=
    ![SNum (Code.imp v w),SNum (concat K v),SNum w,SNum v,SNum K]
  constructor
  · exact subst_closed_slots (normalFormula sentenceDef) ![(#3 : ClosedSemiterm ℒₒᵣ 5)] t
      ![SNum v] (by intro i; fin_cases i; simp [t])
  · exact subst_closed_slots (normalFormula sentenceDef) ![(#2 : ClosedSemiterm ℒₒᵣ 5)] t
      ![SNum w] (by intro i; fin_cases i; simp [t])

theorem discharge_sent (K v w : V) (hv : Code.Sent v) (hw : Code.Sent w) :
    Proof 0 (proofP.eval ⟪K,v,w⟫) (remainingImpTarget K v w).val ∧
      targetP.eval ⟪K,v,w⟫ = (remainingImpTarget K v w).val := by
  let a : F V 0 := NativeSentenceProofFold.sentF v
  let b : F V 0 := NativeSentenceProofFold.sentF w
  let c : F V 0 := remainingImpTarget K v w
  have h := NativeVectorDeductionConcat.discharge_concat K v w
  have he : π₂ (NativeVectorDeductionConcat.state.eval ⟪K,v,w⟫) = (a ➝ b ➝ c).val :=
    h.2.trans (congrArg (fun z : F V 0 => z.val) (literal K v w))
  have hd : Proof 0 (π₁ (NativeVectorDeductionConcat.state.eval ⟪K,v,w⟫))
      (π₂ (NativeVectorDeductionConcat.state.eval ⟪K,v,w⟫)) := by
    have hx := h.2
    change π₂ (NativeVectorDeductionConcat.state.eval ⟪K,v,w⟫) = _ at hx
    rw [hx]
    simpa only [NativeVectorDeductionConcat.proofP,Program.eval_fst] using h.1
  have hi := checkedState (p:=a) (q:=b ➝ c) hd he (absoluteSent_checked v hv).1
  have hh := checkedNext (p:=b) (q:=c) hi (absoluteSent_checked w hw).1
  simpa only [proofP,targetP,state,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,pi₁_pair,pi₂_pair,c] using hh


def verification : Sentence ℒₒᵣ :=
  “∀ a K v w, !pair₃Def a K v w → !(normalFormula sentenceDef) v →
    !(normalFormula sentenceDef) w → ∃ d f, !proofP.graph d a ∧ !targetP.graph f a ∧
     !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

theorem paVerifies : (𝗣𝗔 : ArithmeticTheory) ⊢ verification := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  have he (a K v w : M) (ha : a = ⟪K,v,w⟫) (hv : Code.Sent v) (hw : Code.Sent w) :
      (𝗣𝗔 : ArithmeticTheory).Proof (proofP.eval a) (targetP.eval a) := by
    subst a
    have h := discharge_sent K v w hv hw
    rw [h.2]
    exact (proof_empty _ _).mp h.1
  simpa [verification,models_iff,normalFormula_eval,(Program.impl _).spec.iff,pair₃_defined.iff,
    (Theory.Proof.defined (V:=M) (L:=ℒₒᵣ) (T:=𝗣𝗔)).iff] using he

#print axioms paVerifies
#print axioms discharge_sent
#print axioms proofP_primrec

end
end PropSnd.NumeralRule.NativeVectorDeductionSent