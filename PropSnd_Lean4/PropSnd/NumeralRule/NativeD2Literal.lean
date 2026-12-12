import PropSnd.NumeralRule.NativeD2Guard
import PropSnd.NumeralRule.NativeRankAndAbsolutePR

/-! Paper IV: closure of the original rank predicate under modus ponens.
All three inputs are the user's numerical syntax, including the outer rank.
The resulting proof uses the ordinary PA checker with no additional axioms. -/
namespace PropSnd.NumeralRule.NativeD2Literal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open NativeDeductive (Form F Valid Plan seqP seq stack discharge discharge_ok seqP_ok)
open NamedEncode WitnessVectorBase
open NativeProofNumeralSpecialize (SNum)

open NativeJointTerminal

def literal (i K p q : V) : V :=
  let atK := Internal.atCode vectorNamedProvability i K
  Code.imp (atK (Code.imp p q)) (Code.imp (atK p) (atK q))

def literalF (i K p q : V) : Form V :=
  R i K (SNum (Code.imp p q)) ➝ R i K (SNum p) ➝ R i K (SNum q)

theorem literal_exact (i K p q : V) : (literalF i K p q).val = encodeFormula (literal i K p q) := by
  simp only [literalF,literal,Bootstrapping.Semiformula.imp_def,Bootstrapping.Semiformula.val_or,
    Bootstrapping.Semiformula.val_neg,R_exact,encode_imp,(encode_signed _).2.2]

def targetP : Program :=
  let i := Program.fst .arg
  let K := Program.fst (.snd .arg)
  let p := Program.fst (.snd (.snd .arg))
  let q := Program.snd (.snd (.snd .arg))
  let atK := fun x => Program.call (Internal.atProgram vectorNamedProvability) (.pair i (.pair K x))
  .call encodeFormulaP (.imp (atK (.imp p q)) (.imp (atK p) (atK q)))

theorem targetP_exact (i K p q : V) :
    targetP.eval ⟪i,K,p,q⟫ = encodeFormula (literal i K p q) := by
  simp only [targetP,Program.eval_call,Program.eval_pair,Program.eval_arg,Program.eval_fst,
    Program.eval_snd,pi₁_pair,pi₂_pair,Internal.eval_atProgram,Code.interp_imp,encodeFormulaP_exact,literal]

def proofP : Program :=
  let i := Program.fst .arg
  let K := Program.fst (.snd .arg)
  let p := Program.fst (.snd (.snd .arg))
  let q := Program.snd (.snd (.snd .arg))
  let t := Program.pair i (.pair K (.pair p (.imp p q)))
  let h := Program.pair (.call absoluteRankAndProofP t) (.call absoluteRankAndTargetP t)
  .call (splice conclude) (.pair h (.pair ordinaryState targetP))

theorem proofP_primrec : Primrec (Native.run proofP) := Native.run_primrec _

attribute [local irreducible] splice conclude absoluteRankAndProofP absoluteRankAndTargetP
  ordinaryState targetP in
theorem proof_checked (i K p q : V) (hp : Code.Sent p) (hq : Code.Sent q) :
    Proof 0 (proofP.eval ⟪i,K,p,q⟫) (encodeFormula (literal i K p q)) := by
  let t := Code.imp p q
  let c := ordinaryState.eval ⟪i,K,p,q⟫
  have h : Valid [∼(absoluteRankAnd i K p t),∼(ordinaryF i K p q),literalF i K p q] conclude :=
    conclude_valid (R i K (SNum p)) (R i K (SNum t)) (R i K (SNum (joint p q))) (R i K (SNum q))
  have ha := absoluteRankAndP_checked i K p t hp (sentImp _ _ hp hq)
  have hc : Proof 0 (π₁ c) (ordinaryF i K p q).val := (ordinaryState_checked i K p q hp hq).1
  have ec : π₂ c = (ordinaryF i K p q).val := (ordinaryState_checked i K p q hp hq).2
  have hs := splice_checked h ha.1 hc
  rw [←ec,pair_unpair,literal_exact] at hs
  simp only [proofP,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,pi₁_pair,pi₂_pair,Code.interp_imp,targetP_exact]
  rw [←ha.2] at hs
  exact hs

def verification : Sentence ℒₒᵣ :=
  “∀ i K p q, !sentenceDef p → !sentenceDef q → ∃ x y z d f,
     !pairDef x p q ∧ !pairDef y K x ∧ !pairDef z i y ∧
     !proofP.graph d z ∧ !targetP.graph f z ∧ !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

attribute [local irreducible] proofP targetP in
theorem paVerifiesD2 : (𝗣𝗔 : ArithmeticTheory) ⊢ verification := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [verification,models_iff,(Program.impl _).spec.iff]
  intro i K p q hp hq
  change (𝗣𝗔 : ArithmeticTheory).Proof (proofP.eval ⟪i,K,p,q⟫) (targetP.eval ⟪i,K,p,q⟫)
  rw [targetP_exact]
  exact (proof_empty _ _).mp (proof_checked i K p q hp hq)

end
end PropSnd.NumeralRule.NativeD2Literal

