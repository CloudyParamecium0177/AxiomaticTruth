import PropSnd.NumeralRule.NativeDeductiveProjection
import PropSnd.NumeralRule.NativeDeductiveLiteral

/-! Two separate proof codes, so either implication may be fed directly
to the native checker without an object-language extraction hypothesis. -/
namespace PropSnd.NumeralRule.NativeDeductive
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open NamedEncode WitnessVectorBase

def dirProof (rev : Bool) : Program :=
  .call (project rev) (.pair literalProof literalTarget)

theorem dirProof_primrec (rev : Bool) : Primrec (Native.run (dirProof rev)) := Native.run_primrec _

def dirFormula (rev : Bool) (p q : V) := if rev then Code.imp q p else Code.imp p q

private theorem atom_imp (p q : V) : (atom p ➝ atom q).val = encodeFormula (Code.imp p q) := by
  change neg ℒₒᵣ (encodeFormula p) ^⋎ encodeFormula q = encodeFormula (Code.imp p q)
  rw [encode_imp,(encode_signed p).2.2]

attribute [local irreducible] project literalProof literalTarget in
theorem dirProof_checked (rev : Bool) (i K v w : V) (hv : Code.Sent v) (hw : Code.Sent w) :
    Proof 0 ((dirProof rev).eval ⟪⟪i,K,v⟫,w⟫)
      (encodeFormula (dirFormula rev (left i K v w) (right i K v w))) := by
  let p := left i K v w
  let q := right i K v w
  let d := literalProof.eval ⟪⟪i,K,v⟫,w⟫
  have h : Proof 0 d (atom p ⭤ atom q).val := by
    rw [atom_iff]
    exact literalProof_checked i K v w hv hw
  have hp := project_checked rev (atom p ➝ atom q) (atom q ➝ atom p) h
  have he : (dirProof rev).eval ⟪⟪i,K,v⟫,w⟫ =
      (project rev).eval ⟪d,(atom p ⭤ atom q).val⟫ := by
    simp only [dirProof,Program.eval_call,Program.eval_pair,literalTarget_exact,atom_iff,d,p,q]
  rw [he]
  have hE : encodeFormula (dirFormula rev p q) =
      (if rev then (atom q ➝ atom p) else (atom p ➝ atom q)).val := by
    cases rev
    · exact (atom_imp p q).symm
    · exact (atom_imp q p).symm
  rw [show left i K v w = p from rfl,show right i K v w = q from rfl,hE]
  exact hp

theorem forward_checked (i K v w : V) (hv : Code.Sent v) (hw : Code.Sent w) :
    Proof 0 ((dirProof false).eval ⟪⟪i,K,v⟫,w⟫)
      (encodeFormula (Code.imp
        (Internal.atCode vectorNamedProvability i (concat K v) w)
        (Internal.atCode vectorNamedProvability i K (Code.imp v w)))) :=
  dirProof_checked false i K v w hv hw

theorem reverse_checked (i K v w : V) (hv : Code.Sent v) (hw : Code.Sent w) :
    Proof 0 ((dirProof true).eval ⟪⟪i,K,v⟫,w⟫)
      (encodeFormula (Code.imp
        (Internal.atCode vectorNamedProvability i K (Code.imp v w))
        (Internal.atCode vectorNamedProvability i (concat K v) w))) :=
  dirProof_checked true i K v w hv hw

def dirTarget (rev : Bool) : Program :=
  let a := Program.fst .arg
  let i := Program.fst a
  let K := Program.fst (.snd a)
  let v := Program.snd (.snd a)
  let w := Program.snd .arg
  let atP := fun k z => Program.call (Internal.atProgram vectorNamedProvability) (.pair i (.pair k z))
  let p := atP (.snoc K v) w
  let q := atP K (.imp v w)
  .call encodeFormulaP (if rev then .imp q p else .imp p q)

theorem dirTarget_exact (rev : Bool) (i K v w : V) :
    (dirTarget rev).eval ⟪⟪i,K,v⟫,w⟫ =
      encodeFormula (dirFormula rev (left i K v w) (right i K v w)) := by
  cases rev <;> simp only [dirTarget,dirFormula,Program.eval_call,Program.eval_pair,
    Program.eval_fst,Program.eval_snd,Program.eval_arg,Program.eval_snoc,pi₁_pair,pi₂_pair,
    encodeFormulaP_exact,Code.interp_imp,Internal.eval_atProgram,left,right,
    Bool.false_eq_true,if_false,if_true]

def dirVerification (rev : Bool) : Sentence ℒₒᵣ :=
  “∀ i K v w, !SG v → !SG w → ∃ a e b d f, !pairDef b K v ∧ !pairDef e i b ∧ !pairDef a e w ∧
    !(dirProof rev).graph d a ∧ !(dirTarget rev).graph f a ∧
    !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

attribute [local irreducible] dirProof dirTarget in
theorem paVerifiesDirection (rev : Bool) : (𝗣𝗔 : ArithmeticTheory) ⊢ dirVerification rev := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [dirVerification,models_iff,SG,NativeFixedNormalize.normalFormula_eval,(Program.impl _).spec.iff]
  intro i K v w hv hw
  change (𝗣𝗔 : ArithmeticTheory).Proof ((dirProof rev).eval ⟪⟪i,K,v⟫,w⟫)
    ((dirTarget rev).eval ⟪⟪i,K,v⟫,w⟫)
  rw [dirTarget_exact]
  exact (proof_empty _ _).mp (dirProof_checked rev i K v w hv hw)
end
end PropSnd.NumeralRule.NativeDeductive

