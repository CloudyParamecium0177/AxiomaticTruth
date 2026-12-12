import PropSnd.NumeralRule.PositiveHistoryBudget
import PropSnd.NumeralRule.PositiveHistoryExtended

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code WitnessTable WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 220000
set_option allowUnsafeReducibility true
attribute [local irreducible] vectorNamedProvability historyStep historyStop historyChoice historyMatrix

/-- Terminal selection follows from the surviving positive budget,
including when the trace *already covers s*: terminal choice is proved
rather than inferred from the syntactic stopping disjunction. -/
theorem history_coverage_from_rank_bound {U : V → Prop}
    (cl : Clauses U) (θ : ThetaInduction U)
    (ind : (expanded U).toStruc ⊧ PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB)
    (choice : InternalChoiceLift U) (A : Semisentence ℒₒᵣ 4)
    (s p w k b r : V) (ps : p ≤ s) (hw : Sent w) (hk : ∀ i < len k, Sent (nth k i))
    (rCap : r ≤ p) (prior : U (Code.neg (Internal.atCode vectorNamedProvability r k w)))
    (AExists : ∀ b g : V, ∃ a : V, Semiformula.Evalbm V ![b,g,a,s] A)
    (bound : ∀ h, TraceWalk U (historyStep vectorNamedProvability validFormula updateFormula A growthSourceTable)
      s (historyState p w k b 0) h → len h ≤ r) :
    Nonempty (CoveredHistory U A s p w k b) := by
  obtain ⟨h,walk,n,hn,stop⟩ := history_exists_stopped_actual cl θ ind vectorNamedProvability A s p w k b ps AExists
  have nh : n < len h := hn ▸ lt_add_one n
  have nr : n < r := nh.trans_le (bound h walk)
  let K := stateK (nth h n)
  let B := stateB (nth h n)
  let E := stateE (nth h n)
  have state : nth h n = historyState p w K B E :=
    historyWalk_state A s p w k b h walk n nh
  have budget : U (Code.neg (Internal.atCode vectorNamedProvability (r-n) K w)) :=
    historyWalk_budget cl θ choice A s p w k b h r walk hw hk rCap prior n nh nr.le
  obtain ⟨a,ha⟩ := (zero_or_succ (r-n)).resolve_left (ne_of_gt (tsub_pos_of_lt nr))
  rw [ha] at budget
  have ac : a ≤ p := (lt_add_one a).le.trans ((ha ▸ (tsub_le_self : r - n ≤ r)).trans rCap)
  have eligible := choice K B w a hw
    (historyWalk_entries_sent A s p w k b h walk hk n nh) budget
  have sel := (historyChoice_exists_iff cl θ vectorNamedProvability validFormula updateFormula s K B w p ps).mpr
    ⟨a,ac,eligible⟩
  have stop' := (historyStop_state U vectorNamedProvability validFormula updateFormula s p w K B E).mp (state ▸ stop)
  have cover : s ≤ B := stop'.resolve_right (fun err =>
    ((historyFailure_read U vectorNamedProvability validFormula updateFormula K B w p).mp err) a ac eligible)
  obtain ⟨j,v,hj⟩ := sel
  exact ⟨⟨h,n,K,B,E,j,v,walk,hn,state,cover,hj⟩⟩

end PropSnd.NumeralRule.PositiveHistory
