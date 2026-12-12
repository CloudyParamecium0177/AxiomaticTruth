import PropSnd.NumeralRule.PositiveHistoryCompatibility
import PropSnd.NumeralRule.PositiveHistoryExtended

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code WitnessTable WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem historyWalk_terminal_entries_mono {U : V → Prop}
    (ind : (expanded U).toStruc ⊧ PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB)
    (base : Semisentence ℒₒᵣ 2) (A : Semisentence ℒₒᵣ 4)
    (single : HistoryMajorantSingle (V:=V) A)
    (s t p w k₀ b₀ h h' i i' k k' b b' e e' j j' v v' a : V)
    (st : s ≤ t)
    (hs : TraceWalk U (historyStep base validFormula updateFormula A growthSourceTable)
      s (historyState p w k₀ b₀ 0) h)
    (ht : TraceWalk U (historyStep base validFormula updateFormula A growthSourceTable)
      t (historyState p w k₀ b₀ 0) h')
    (hi : i+1 = len h) (hi' : i'+1 = len h')
    (he : nth h i = historyState p w k b e)
    (he' : nth h' i' = historyState p w k' b' e')
    (hb' : t ≤ b')
    (hc : Semiformula.Eval (expanded U) ![k,b,w,p,j,v] Empty.elim
      (historyChoice base validFormula updateFormula))
    (hc' : Semiformula.Eval (expanded U) ![k',b',w,p,j',v'] Empty.elim
      (historyChoice base validFormula updateFormula))
    (ha : hasEntry (updateP.eval ⟪k,⟪b,v⟫⟫) a) :
    hasEntry (updateP.eval ⟪k',⟪b',v'⟫⟫) a := by
  have hbi : t ≤ stateB (nth h' i') := by
    simpa [he',stateB,historyState] using hb'
  have more := historyWalk_length_mono ind base A single s t _ h h' i' st hs ht hi' hbi
  have ile : i ≤ i' := by
    rw [←hi,←hi'] at more
    exact le_of_add_le_add_right more
  have il : i < len h := hi ▸ lt_add_one i
  have il' : i' < len h' := hi' ▸ lt_add_one i'
  have common := historyWalk_common_prefix ind base A single s t _ h h' hs ht i il (ile.trans_lt il')
  have hci : nth h' i = historyState p w k b e := common.symm.trans he
  rcases lt_or_eq_of_le ile with before | same
  · have next : i+1 ≤ i' := not_lt.mp (fun H => (lt_succ_iff_le.mp H).not_gt before)
    have next' : i+1 < len h' := next.trans_lt il'
    have walk : TraceStep U (historyStep base validFormula updateFormula A growthSourceTable)
        t (historyState p w k b e) (nth h' (i+1)) := hci ▸ ht.2.2 i next'
    have out := historyStep_terminal_table base A t p w k b e j v _ hc walk
    have keep := historyWalk_retains_entries base A t _ h' ht (i+1) i' il' next
    obtain ⟨r,hr,hr'⟩ := ha
    apply update_retains_hasEntry
    have H : hasEntry (stateK (nth h' i')) a := by
      rw [←out.2] at hr hr'
      exact ⟨r,hr.trans_le keep.1,(keep.2 r hr).trans hr'⟩
    simpa [he',stateK,historyState] using H
  · have sameState : historyState p w k b e = historyState p w k' b' e' :=
      hci.symm.trans (same.symm ▸ he')
    have fields := historyState_inj sameState
    rcases fields with ⟨_,_,rfl,rfl,rfl⟩
    obtain ⟨_,rfl⟩ := historyChoice_unique U base validFormula updateFormula k b w p j j' v v' hc hc'
    exact ha


noncomputable def CoveredHistory.out {U : V → Prop} {A : Semisentence ℒₒᵣ 4}
    {t p w k b : V} (cov : CoveredHistory U A t p w k b) : V :=
  updateP.eval ⟪cov.termK,⟪cov.termB,cov.table⟫⟫

theorem CoveredHistory.out_retains {U : V → Prop} {A : Semisentence ℒₒᵣ 4}
    (ind : (expanded U).toStruc ⊧ PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB)
    (single : HistoryMajorantSingle (V:=V) A)
    {s t p w k b : V} (st : s ≤ t)
    (cov : CoveredHistory U A s p w k b) (cov' : CoveredHistory U A t p w k b)
    {a : V} (h : hasEntry cov.out a) : hasEntry cov'.out a :=
  historyWalk_terminal_entries_mono ind vectorNamedProvability A single s t p w k b cov.trace cov'.trace
    cov.index cov'.index cov.termK cov'.termK cov.termB cov'.termB cov.evidence cov'.evidence
    cov.rank cov'.rank cov.table cov'.table a st cov.walk cov'.walk cov.last cov'.last cov.state cov'.state
    cov'.covers cov.choice cov'.choice h

end PropSnd.NumeralRule.PositiveHistory
