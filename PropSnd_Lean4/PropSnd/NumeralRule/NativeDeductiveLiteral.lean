import PropSnd.NumeralRule.NativeDeductiveIteration
import PropSnd.NumeralRule.NativeDeductiveLiteralBody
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
open NativeDeductionMonoSpecialize
private def numP (x : Program) := Program.call encodeTermProgram (.num x)
private theorem numP_eval (x : Program) (a : V) : (numP x).eval a = (SNum (x.eval a)).val := by
  change (numP x).eval a = PropSnd.Definability.successorNumeral (x.eval a)
  simpa [numP,Program.num,Program.shift,Program.loop,Code.num,Code.shift,encodeTerm] using
    encode_numeral (x.eval a)

/-- Input ⟪⟪i,K,v⟫,w⟫. Specialize at both exact numeral arguments,
then discharge both guards using the absolute sentence and literal graph proofs. -/
def literalState : Program :=
  let t := Program.fst .arg
  let v := Program.snd (.snd t)
  let w := Program.snd .arg
  let st := Program.pair (.call proofP t) (.call target t)
  let s := Program.call specializeTwoP (.pair st (.pair (numP w) (numP (.imp v w))))
  let h := Program.call mpState (.pair s (.call NativeReplaceFormula.absoluteSentProof w))
  .call mpState (.pair h (.call NativeLiteralVectorImp.impProof (.pair v w)))

def literalProof : Program := .fst literalState

theorem literalProof_primrec : Primrec (Native.run literalProof) := Native.run_primrec _

attribute [local irreducible] proofP target specializeTwoP mpState
    NativeReplaceFormula.absoluteSentProof NativeLiteralVectorImp.impProof in
theorem literalProof_checked (i K v w : V) (hv : Code.Sent v) (hw : Code.Sent w) :
    Proof 0 (literalProof.eval ⟪⟪i,K,v⟫,w⟫)
      (encodeFormula (Code.iffCode (left i K v w) (right i K v w))) := by
  let t := ⟪i,K,v⟫
  let d := proofP.eval t
  let s := specializeTwoP.eval ⟪⟪d,(deductionTarget i K v).val⟫,
    (SNum w).val,(SNum (Code.imp v w)).val⟫
  let p := NativeSentenceProofFold.sentF w
  let q := NativeLiteralVectorImp.targetF v w
  let r := atom (left i K v w) ⭤ atom (right i K v w)
  have h := specializeTwoP_exact d (deductionBody i K v) (SNum w) (SNum (Code.imp v w))
    (proofP_checked i K v hv)
  have e : π₂ s = (p ➝ q ➝ r).val :=
    h.1.trans (congrArg (fun z : Form V => z.val) (instantiated_body i K v w))
  have hi := checkedState (p:=p) (q:=q ➝ r) h.2 e (NativeReplaceFormula.absoluteSent_checked w hw).1
  have ho := checkedNext (p:=q) (q:=r) hi (NativeLiteralVectorImp.impProof_checked v w)
  simp only [literalProof,literalState,Program.eval_call,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,Program.eval_pair,pi₁_pair,pi₂_pair,numP_eval,Code.interp_imp,
    target_exact i K v hv,←atom_iff]
  exact ho.1

def literalTarget : Program :=
  let a := Program.fst .arg
  let i := Program.fst a
  let K := Program.fst (.snd a)
  let v := Program.snd (.snd a)
  let w := Program.snd .arg
  let atP := fun k z => Program.call (Internal.atProgram vectorNamedProvability) (.pair i (.pair k z))
  .call encodeFormulaP (.iffCode (atP (.snoc K v) w) (atP K (.imp v w)))

theorem literalTarget_exact (i K v w : V) :
    literalTarget.eval ⟪⟪i,K,v⟫,w⟫ =
      encodeFormula (Code.iffCode (left i K v w) (right i K v w)) := by
  simp only [literalTarget,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,Program.eval_snoc,pi₁_pair,pi₂_pair,encodeFormulaP_exact,Code.interp_imp,
    Code.interp_iff,Internal.eval_atProgram,left,right]

def literalVerification : Sentence ℒₒᵣ :=
  “∀ i K v w, !SG v → !SG w → ∃ a e b d f, !pairDef b K v ∧ !pairDef e i b ∧ !pairDef a e w ∧
    !literalProof.graph d a ∧ !literalTarget.graph f a ∧
    !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

attribute [local irreducible] literalProof literalTarget in
theorem paVerifiesLiteral : (𝗣𝗔 : ArithmeticTheory) ⊢ literalVerification := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [literalVerification,models_iff,SG,NativeFixedNormalize.normalFormula_eval,(Program.impl _).spec.iff]
  intro i K v w hv hw
  change (𝗣𝗔 : ArithmeticTheory).Proof (literalProof.eval ⟪⟪i,K,v⟫,w⟫)
    (literalTarget.eval ⟪⟪i,K,v⟫,w⟫)
  rw [literalTarget_exact]
  exact (proof_empty _ _).mp (literalProof_checked i K v w hv hw)
end
end PropSnd.NumeralRule.NativeDeductive

