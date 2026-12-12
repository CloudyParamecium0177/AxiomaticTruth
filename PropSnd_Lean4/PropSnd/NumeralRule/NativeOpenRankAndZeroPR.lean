import PropSnd.NumeralRule.PositiveHistoryD2OpenZero
import PropSnd.NumeralRule.NativeProofTermSpecialize
import PropSnd.NumeralRule.NativeOpenRankMonoPR
import PropSnd.NumeralRule.FinitePAProofEmpty

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeFixedNormalize PositiveHistory WitnessVectorBase
  NativeProofTermSpecialize PropSnd.Definability PropSnd.Arithmetic.Code PropSnd.Witness
open NativeProofNumeralSpecialize (specializeState specializeState_checked)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
set_option maxHeartbeats 1600000
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev F0 (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
private abbrev JS := normalFormula vectorAndGraph
private abbrev SS := normalFormula PropSnd.Arithmetic.sentenceDef
private abbrev SZ := normalFormula (stage vectorNamedProvability 0)

private def zeroCutBody : Semisentence ℒₒᵣ 4 :=
  “p q r K. !JS r p q → !SS p → !SS q → !SZ K p → !SZ K q → !SZ K r”
private def zeroCutSentence : Sentence ℒₒᵣ := ∀' ∀' ∀' ∀' zeroCutBody
open private mapSlots from PropSnd.NumeralRule.PositiveHistoryD2Arithmetic in
private theorem paZeroCut : PA ⊢ zeroCutSentence := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] zeroCutSentence
  simp [zeroCutSentence,zeroCutBody,mapSlots,normalFormula_eval]
  intro K r q p hJ _ _ hP hQ
  have e : (fun i => FirstOrder.Semiterm.val (standardModel M) ![p,q,r,K] Empty.elim
      (![ (#2 : ClosedSemiterm ℒₒᵣ 4),#0,#1] i)) = ![r,p,q] := by
    funext i; fin_cases i <;> rfl
  rw [e,vectorAndGraph_read] at hJ
  change r = PropSnd.Arithmetic.Code.and p q at hJ
  subst r
  have hp := (eval_stage vectorNamedProvability 0 K p).mp hP
  have hq := (eval_stage vectorNamedProvability 0 K q).mp hQ
  exact (eval_stage vectorNamedProvability 0 K (PropSnd.Arithmetic.Code.and p q)).mpr
    ⟨sentAnd _ _ hp.1 hq.1,vector_base_and hp.2 hq.2⟩

open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport in
open private vectorZero_open from PropSnd.NumeralRule.PositiveHistoryOpenConsequenceZero in
theorem openRankAndZero_exact (K : V) :
    (⌜zeroCutBody⌝ : F0 V 4).subst ![#'0,#'1,#'2,(SNum K).bShift.bShift.bShift] =
      openRankAndBody 0 K := by
  let W : Bootstrapping.SemitermVec V ℒₒᵣ 4 3 := ![#'0,#'1,#'2,(SNum K).bShift.bShift.bShift]
  have e0 : ((Bootstrapping.Semiterm.subst W)⨟ fun k => (⌜(![(#2 : ClosedSemiterm ℒₒᵣ 4),#0,#1] k)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![#'2,#'0,#'1] := by
    funext k; fin_cases k <;> simp [W]
  have e1 : ((Bootstrapping.Semiterm.subst W)⨟ fun k => (⌜(![(#0 : ClosedSemiterm ℒₒᵣ 4)] k)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![#'0] := by
    funext k; fin_cases k ; simp [W]
  have e2 : ((Bootstrapping.Semiterm.subst W)⨟ fun k => (⌜(![(#1 : ClosedSemiterm ℒₒᵣ 4)] k)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![#'1] := by
    funext k; fin_cases k ; simp [W]
  have e3 : ((Bootstrapping.Semiterm.subst W)⨟ fun k => (⌜(![(#3 : ClosedSemiterm ℒₒᵣ 4),#0] k)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![(SNum K).bShift.bShift.bShift,#'0] := by
    funext k; fin_cases k <;> simp [W]
  have e4 : ((Bootstrapping.Semiterm.subst W)⨟ fun k => (⌜(![(#3 : ClosedSemiterm ℒₒᵣ 4),#1] k)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![(SNum K).bShift.bShift.bShift,#'1] := by
    funext k; fin_cases k <;> simp [W]
  have e5 : ((Bootstrapping.Semiterm.subst W)⨟ fun k => (⌜(![(#3 : ClosedSemiterm ℒₒᵣ 4),#2] k)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![(SNum K).bShift.bShift.bShift,#'2] := by
    funext k; fin_cases k <;> simp [W]
  change (⌜zeroCutBody⌝ : F0 V 4).subst W = _
  simp only [zeroCutBody,LCWQIsoGödelQuote.imply,quoteSubst,openRankAndBody,
    Bootstrapping.Semiformula.substs_imp,vectorZero_open,Bootstrapping.Semiformula.substs_substs,
    e0,e1,e2,e3,e4,e5]
  have hNum (x : Bootstrapping.Semiterm V ℒₒᵣ 3) :
      (SNum K).bShift.subst (![x] : Bootstrapping.SemitermVec V ℒₒᵣ 1 3) =
        (SNum K).bShift.bShift.bShift := by
    apply Bootstrapping.Semiterm.ext
    change termSubst ℒₒᵣ (Bootstrapping.SemitermVec.val (n:=3) (k:=1) ![x])
      (termBShift ℒₒᵣ (successorNumeral K)) =
        termBShift ℒₒᵣ (termBShift ℒₒᵣ (termBShift ℒₒᵣ (successorNumeral K)))
    simp only [successorNumeral_termBShift,
      successorNumeral_termSubst K (Bootstrapping.SemitermVec.isSemitermVec (n:=3) (k:=1) ![x])]
  simp [hNum]

private def zF : ℕ := ⌜zeroCutSentence⌝
private def zD : ℕ := ⌜paZeroCut.get⌝
private theorem zProof :
    Proof (V:=V) 0 (↑zD : V) (↑zF : V) := by
  have eD : (↑zD : V) = (⌜paZeroCut.get⌝ : V) :=
    coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ) paZeroCut.get
  have eF : (↑zF : V) = (⌜zeroCutSentence⌝ : V) :=
    FirstOrder.Sentence.coe_quote_eq_quote (V:=V) zeroCutSentence
  rw [eD,eF,proof_empty]
  exact proof_of_quote_proof (V:=V) paZeroCut.get

def openRankAndZeroStateP : Program :=
  .call specializeState (.pair (.pair (.constant zD) (.constant zF)) .arg)

attribute [local irreducible] specializeState zF zD in
theorem openRankAndZeroStateP_checked (K : V) :
    let st := openRankAndZeroStateP.eval K
    π₂ st = (openRankAnd 0 K).val ∧ Proof 0 (π₁ st) (π₂ st) := by
  let M : F0 V 1 := ∀' ∀' ∀' (⌜zeroCutBody⌝ : F0 V 4)
  have eF : (↑zF : V) = (∀' M : F0 V 0).val := by
    have e : (↑zF : V) = (⌜zeroCutSentence⌝ : V) := by
      simpa only [zF] using (FirstOrder.Sentence.coe_quote_eq_quote (V:=V) zeroCutSentence)
    exact e.trans (by simp only [M,zeroCutSentence,FirstOrder.Sentence.quote_eq,LCWQIsoGödelQuote.all])
  have H := specializeState_checked K M.isSemiformula_one (eF ▸ zProof (V:=V))
  change let st := specializeState.eval ⟪⟪(↑zD : V),(∀' M : F0 V 0).val⟫,K⟫
    π₂ st = (M.subst ![SNum K]).val ∧ Proof 0 (π₁ st) (π₂ st) at H
  have es : M.subst ![SNum K] = openRankAnd 0 K := by
    simp [M,Bootstrapping.Semiformula.substs_all,Bootstrapping.SemitermVec.q,openRankAnd,openRankAndZero_exact]
  rw [es,←eF] at H
  simpa only [openRankAndZeroStateP,Program.eval_call,Program.eval_pair,Program.eval_constant,Program.eval_arg] using H

end
end PropSnd.NumeralRule.NativeJointTerminal
