import PropSnd.NumeralRule.NativeD2Join
import PropSnd.NumeralRule.NativeTermFourSpecialize
import PropSnd.NumeralRule.NativeFreshArithmeticPR
import PropSnd.NumeralRule.PositiveHistoryD3FreshNative
import PropSnd.NumeralRule.PositiveHistoryOpenConsequenceZero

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

open PositiveHistory NativeFreshArithmetic
open NativeFixedNormalize (normalFormula)
open NativeDeductive (SG IG)
open private pa_zeroConsequence zeroConsequenceBody V0 vectorZero_open from PropSnd.NumeralRule.PositiveHistoryOpenConsequenceZero
open private subst_closed_slots from PropSnd.NumeralRule.NativeReplaceCell
open NativeProofTermSpecialize
abbrev Tm (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ

abbrev VG := normalFormula vectorNamedProvability
def G (K : V) (p q a : Tm V) : Form V := openConjGuard (SNum K) p q a
def R (i K : V) (p : Tm V) : Form V := d3RankPred i K p
def liftTarget (i K : V) (p q a : Tm V) : Form V := G K p q a ➝ R i K p ➝ R i K q

theorem R_exact (i K p : V) :
    (R i K (SNum p)).val = encodeFormula (Internal.atCode vectorNamedProvability i K p) :=
  instantiate_encodeFormula 0 p (Internal.template vectorNamedProvability i K)

theorem zero_exact (K : V) (p : Tm V) :
    R 0 K p = (⌜V0⌝ : F V 2).subst ![SNum K,p] := by
  unfold R d3RankPred
  rw [vectorZero_open]
  simp [Bootstrapping.Semiformula.substs_substs]
  rfl

def zeroBody : Semisentence ℒₒᵣ 4 :=
  “p q a K. (!IG a p q ∧ !SG q ∧ !VG K a) → !V0 K p → !V0 K q”

theorem zeroValid : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' zeroBody := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ h
  have H := models_of_provable h pa_zeroConsequence
  change Semiformula.Evalbm M ![] (∀' ∀' ∀' ∀' zeroConsequenceBody) at H
  change Semiformula.Evalbm M ![] (∀' ∀' ∀' ∀' zeroBody)
  simp only [zeroBody,Semiformula.eval_all,LogicalConnective.HomClass.map_imply,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq]
  simp only [zeroConsequenceBody,Semiformula.eval_all,LogicalConnective.HomClass.map_imply] at H
  intro K a q p hg
  exact H K a q p hg.2.2 hg.2.1 hg.1

theorem zeroShape (K : V) (p q a : Tm V) : (⌜zeroBody⌝ : F V 4).subst ![p,q,a,SNum K] =
    liftTarget 0 K p q a := by
  let ts : Bootstrapping.SemitermVec V ℒₒᵣ 4 0 := ![p,q,a,SNum K]
  have hi := subst_closed_slots IG (![(#2 : ClosedSemiterm ℒₒᵣ 4),#0,#1]) ts
    ![a,p,q] (by intro i; fin_cases i <;> simp [ts])
  have hs := subst_closed_slots SG (![(#1 : ClosedSemiterm ℒₒᵣ 4)]) ts
    ![q] (by intro i; fin_cases i; simp [ts])
  have hv := subst_closed_slots VG (![(#3 : ClosedSemiterm ℒₒᵣ 4),#2]) ts
    ![SNum K,a] (by intro i; fin_cases i <;> simp [ts])
  have hp := subst_closed_slots V0 (![(#3 : ClosedSemiterm ℒₒᵣ 4),#0]) ts
    ![SNum K,p] (by intro i; fin_cases i <;> simp [ts])
  have hq := subst_closed_slots V0 (![(#3 : ClosedSemiterm ℒₒᵣ 4),#1]) ts
    ![SNum K,q] (by intro i; fin_cases i <;> simp [ts])
  change (⌜zeroBody⌝ : F V 4).subst ts = _
  simp only [zeroBody,liftTarget,zero_exact,LCWQIsoGödelQuote.imply,LCWQIsoGödelQuote.and,
    Bootstrapping.Semiformula.substs_imp,Bootstrapping.Semiformula.substs_and,hi,hs,hv,hp,hq]
  rfl

private def zeroSentence : Sentence ℒₒᵣ := ∀' ∀' ∀' ∀' zeroBody
private def zeroNat : Nat := ⌜zeroValid.get⌝
private def zeroForm : Nat := ⌜zeroSentence⌝

def numP (x : Program) := Program.call encodeTermProgram (.num x)
theorem numP_eval (x : Program) (a : V) : (numP x).eval a = (SNum (x.eval a)).val := by
  change (numP x).eval a = PropSnd.Definability.successorNumeral (x.eval a)
  simpa [numP,Program.num,Program.shift,Program.loop,Code.num,Code.shift,encodeTerm] using
    encode_numeral (x.eval a)

def zeroState : Program :=
  let K := Program.fst .arg
  let p := Program.fst (.snd .arg)
  let q := Program.fst (.snd (.snd .arg))
  let a := Program.snd (.snd (.snd .arg))
  .call fourTermState (.pair (.pair (.constant zeroNat) (.constant zeroForm))
    (.pair p (.pair q (.pair a (numP K)))))

private theorem zeroFormula :
    (zeroForm : V) = (∀' ∀' ∀' ∀' (⌜zeroBody⌝ : F V 4)).val :=
  (FirstOrder.Sentence.coe_quote_eq_quote (V:=V) zeroSentence).trans
    (by simp only [zeroSentence,FirstOrder.Sentence.quote_eq,LCWQIsoGödelQuote.all])

private theorem zeroProof : Proof 0 (zeroNat:V) (zeroForm:V) := by
  rw [proof_empty]
  unfold zeroNat zeroForm
  rw [FirstOrder.Sentence.coe_quote_eq_quote (V:=V) zeroSentence,coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ)]
  exact proof_of_quote_proof (V:=V) zeroValid.get

attribute [local irreducible] zeroNat zeroForm zeroBody fourTermState in
theorem zeroState_checked (K : V) (p q a : Tm V) :
    let z := zeroState.eval ⟪K,p.val,q.val,a.val⟫
    Proof 0 (π₁ z) (liftTarget 0 K p q a).val ∧ π₂ z = (liftTarget 0 K p q a).val := by
  have hp := zeroProof (V:=V)
  rw [zeroFormula] at hp
  have H := fourTermState_checked (⌜zeroBody⌝ : F V 4) p q a (SNum K) hp
  dsimp only at H
  rw [zeroShape] at H
  simp only [zeroState,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,Program.eval_constant,pi₁_pair,pi₂_pair,numP_eval,zeroFormula]
  exact ⟨H.1 ▸ H.2,H.1⟩

end
end PropSnd.NumeralRule.NativeD2Literal

