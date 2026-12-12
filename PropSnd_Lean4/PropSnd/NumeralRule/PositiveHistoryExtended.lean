import PropSnd.NumeralRule.PositiveHistoryTerminalAgreement
import PropSnd.NumeralRule.PositiveHistoryCode

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic Classical
open Code WitnessTable WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

structure CoveredHistory (U : V → Prop) (A : Semisentence ℒₒᵣ 4) (s p w k b : V) where
  trace : V
  index : V
  termK : V
  termB : V
  evidence : V
  rank : V
  table : V
  walk : TraceWalk U (historyStep vectorNamedProvability validFormula updateFormula A growthSourceTable)
    s (historyState p w k b 0) trace
  last : index+1 = len trace
  state : nth trace index = historyState p w termK termB evidence
  covers : s ≤ termB
  choice : Semiformula.Eval (expanded U) ![termK,termB,w,p,rank,table] Empty.elim
    (historyChoice vectorNamedProvability validFormula updateFormula)

noncomputable def historyExtended (U : V → Prop) (A : Semisentence ℒₒᵣ 4) (p w k b : V) (s : V) : Prop :=
  if s < p ∨ ¬ Sent s then U s else
    Semiformula.Eval (expanded U) ![s,p,w,k,b] Empty.elim (historyPositive vectorNamedProvability A)

theorem historyExtended_off {U : V → Prop} (A : Semisentence ℒₒᵣ 4) (p w k b s : V) (h : ¬ Sent s) :
    historyExtended U A p w k b s ↔ U s := by simp [historyExtended,h]

theorem historyExtended_from_cover {U : V → Prop}
    (cl : Clauses U) (θ : ThetaInduction U)
    (ind : (expanded U).toStruc ⊧ PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB)
    (A : Semisentence ℒₒᵣ 4) (single : HistoryMajorantSingle (V:=V) A)
    (s t p w k b : V) (hw : Sent w)
    (lo : p ≤ s) (le : s ≤ t) (hs : Sent s)
    (cov : CoveredHistory U A s p w k b) (cov' : CoveredHistory U A t p w k b) :
    historyExtended U A p w k b s ↔ bit cov'.table s = 1 := by
  rw [historyExtended,if_neg (not_or.mpr ⟨not_lt_of_ge lo,fun H => H hs⟩),
    historyPositive_read]
  constructor
  · rintro ⟨h,i,k',b',e,j,v,walk,last,state,covers,choice,_,bitPos⟩
    have ag := historyWalk_terminal_sign_agrees cl θ ind A single s t p w k b h cov'.trace
      i cov'.index k' cov'.termK b' cov'.termB e cov'.evidence j cov'.rank v cov'.table s le hw
      walk cov'.walk last cov'.last state cov'.state covers cov'.covers choice cov'.choice le_rfl hs
    exact ag.mp bitPos
  · intro bpos
    have ag := historyWalk_terminal_sign_agrees cl θ ind A single s t p w k b cov.trace cov'.trace
      cov.index cov'.index cov.termK cov'.termK cov.termB cov'.termB cov.evidence cov'.evidence
      cov.rank cov'.rank cov.table cov'.table s le hw cov.walk cov'.walk cov.last cov'.last
      cov.state cov'.state cov.covers cov'.covers cov.choice cov'.choice le_rfl hs
    exact ⟨cov.trace,cov.index,cov.termK,cov.termB,cov.evidence,cov.rank,cov.table,
      cov.walk,cov.last,cov.state,cov.covers,cov.choice,hs,ag.mpr bpos⟩

/-- Once coverage and preservation of the initial source prefix are
established, the executable reported decisions have actual bounded
coding on the same structure. Off-sentence cases use actual U coding,
not a hidden typing axiom. -/
theorem historyExtended_theta {U : V → Prop}
    (ct : (expanded U).toStruc ⊧* CT0) (cl : Clauses U) (θ : ThetaInduction U)
    (ind : (expanded U).toStruc ⊧ PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB)
    (A : Semisentence ℒₒᵣ 4) (single : HistoryMajorantSingle (V:=V) A)
    (p w k b : V) (hw : Sent w)
    (cover : ∀ t, p ≤ t → Nonempty (CoveredHistory U A t p w k b))
    (initial : ∀ t (cov : CoveredHistory U A t p w k b) s, s < p → Sent s →
      (U s ↔ bit cov.table s = 1)) :
    ThetaInduction (historyExtended U A p w k b) := by
  apply theta_history_merge_CT0 ct (historyExtended_off A p w k b)
  intro B
  let t := max p B
  obtain ⟨cov⟩ := cover t (le_max_left _ _)
  refine ⟨cov.table, ?_⟩
  intro s hs hsent
  by_cases hp : s < p
  · rw [historyExtended,if_pos (Or.inl hp)]
    exact initial t cov s hp hsent
  · obtain ⟨prev⟩ := cover s (le_of_not_gt hp)
    exact historyExtended_from_cover cl θ ind A single s t p w k b hw (le_of_not_gt hp)
      (hs.trans (le_max_right _ _)) hsent prev cov

end PropSnd.NumeralRule.PositiveHistory
