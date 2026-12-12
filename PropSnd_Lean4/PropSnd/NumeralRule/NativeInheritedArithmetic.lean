import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.PositiveHistoryNegativeStep
import PropSnd.NumeralRule.PositiveHistoryTerminalArithmetic

namespace PropSnd.NumeralRule.NativeInheritedArithmetic
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open NamedEncode WitnessVectorBase PositiveHistory NativeNegativeQuery NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 820000
set_option maxRecDepth 3500

private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev SNT := normalFormula sentenceDef
private abbrev IG := normalFormula vectorImpGraph
private abbrev VG := normalFormula vectorNamedProvability
private abbrev NT := normalFormula (Internal.terminal vectorNamedProvability)
private abbrev RG := normalFormula Internal.inRange

def inheritedTerminalBody : Semisentence ℒₒᵣ 4 :=
  “a q p K. (!SNT p ∧ !SNT q ∧ !IG a p q ∧ !VG K a) → !NT K q p”

def inheritedTerminalSentence : Sentence ℒₒᵣ := ∀' ∀' ∀' ∀' inheritedTerminalBody

open private eval_terminal from PropSnd.NumeralRule.Interpretation in
theorem paInheritedTerminal : PA ⊢ inheritedTerminalSentence := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] inheritedTerminalSentence
  simp [inheritedTerminalSentence,inheritedTerminalBody,normalFormula_eval]
  intro K p q a hP hQ hG hV
  have eS (t : Fin 4) : (fun j => FirstOrder.Semiterm.val (standardModel M) ![a,q,p,K] Empty.elim
        (![ (#t : ClosedSemiterm ℒₒᵣ 4)] j)) = ![(![a,q,p,K] : Fin 4 → M) t] := by
    funext j; fin_cases j; rfl
  have eG : (fun j => FirstOrder.Semiterm.val (standardModel M) ![a,q,p,K] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 4),#2,#1] j)) = ![a,p,q] := by
    funext j; fin_cases j <;> rfl
  have eV : (fun j => FirstOrder.Semiterm.val (standardModel M) ![a,q,p,K] Empty.elim
      (![ (#3 : ClosedSemiterm ℒₒᵣ 4),#0] j)) = ![K,a] := by
    funext j; fin_cases j <;> rfl
  have eT : (fun j => FirstOrder.Semiterm.val (standardModel M) ![a,q,p,K] Empty.elim
      (![ (#3 : ClosedSemiterm ℒₒᵣ 4),#1,#2] j)) = ![K,q,p] := by
    funext j; fin_cases j <;> rfl
  rw [eG,vectorImpGraph_read] at hG
  rw [eV] at hV
  rw [eT,eval_terminal]
  have hp : Sent p := hP
  have hq : Sent q := hQ
  have hAll : Sent (allQ 0 p) := sent_all (fun x r _ => hp x r)
  exact ⟨hq,hAll,vector_base_postcompose hAll (vector_base_vacuous_terminal hp K) (hG ▸ hV)⟩

def inheritedRangeBody : Semisentence ℒₒᵣ 2 :=
  “u p. (!SNT p ∧ !RG p u) → p=u”

def inheritedRangeSentence : Sentence ℒₒᵣ := ∀' ∀' inheritedRangeBody

open private eval_range from PropSnd.NumeralRule.Interpretation in
theorem paInheritedRange : PA ⊢ inheritedRangeSentence := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] inheritedRangeSentence
  simp [inheritedRangeSentence,inheritedRangeBody,normalFormula_eval]
  intro p u hP hR
  have eR : (fun i => FirstOrder.Semiterm.val (standardModel M) ![u,p] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 2),#0] i)) = ![p,u] := by
    funext i; fin_cases i <;> rfl
  rw [eR,eval_range] at hR
  obtain ⟨x,hx⟩ := hR
  have hp : Sent p := by simpa using hP
  exact (hx.trans (hp 0 (Code.num x))).symm

open private body closedCritical from PropSnd.NumeralRule.Interpretation
open private literalQuery_sent from PropSnd.NumeralRule.PositiveHistoryNegativeRankRange

/-- All sentences sent through the guard-requiring local consequence
in the STEP successor are actually sentences even at internal i.
No tidiness of an arbitrary quantified m is assumed. -/
theorem step_postcompose_pairs_sent (i K w m x : V) :
    let b := vectorNamedProvability
    let f := Internal.template b i K
    let t := qf 3 ![num K,num w,num m] (Internal.terminal b)
    let rq := literalQuery m f
    let B := Code.neg (body b K w (variableTerm 1) f)
    let A := Code.neg (Internal.atCode b i K w)
    let C := allQ 1 B
    Sent (Code.neg t) ∧ Sent (Code.neg rq) ∧
    Sent (Code.neg (Code.and t rq)) ∧
    Sent (Code.neg (Internal.atCode b i K (replace 0 (num x) m))) ∧
    Sent (replace 1 (num m) B) ∧ Sent (replace 0 (num m) (rejectReabstract B)) ∧
    Sent (Code.and A C) ∧ Sent (Code.neg (Internal.atCode b (i+1) K w)) := by
  let b := vectorNamedProvability
  let f := Internal.template b i K
  let t := qf 3 ![num K,num w,num m] (Internal.terminal b)
  let rq := literalQuery m f
  let B := Code.neg (body b K w (variableTerm 1) f)
  have ht : Sent t := sent_qf 3 (fun j => by fin_cases j <;> exact num_closed _) _
  have hr : Sent rq := literalQuery_sent (Internal.only_template b K i)
  have hClose : Sent (exQ 1 (body b K w (variableTerm 1) f)) := by
    have honly := Internal.only_critical b K f (Internal.only_template b K i)
    have hs := sentInstance (sent_all honly) w
    exact closedCritical b K w f ▸ hs
  have hB : Sent (allQ 1 B) := sent_of_sent_neg hClose
  have hOnly : Only 1 B := by
    intro z r hz
    have hs := hB z r
    rw [sub_allQ,if_neg (Ne.symm hz)] at hs
    exact (PropSnd.Hilbert.allQ_inj hs).2
  exact ⟨sentNeg _ ht,sentNeg _ hr,sentNeg _ (sentAnd _ _ ht hr),
    sentNeg _ (Internal.sent_atCode b i K _),
    sentInstance hB m,sentInstance (sent_all (rejectReabstract_only hOnly)) m,
    sentAnd _ _ (sentNeg _ (Internal.sent_atCode b i K w)) hB,
      sentNeg _ (Internal.sent_atCode b (i+1) K w)⟩

end
end PropSnd.NumeralRule.NativeInheritedArithmetic
