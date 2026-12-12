import PropSnd.NumeralRule.PositiveHistoryTransition
import PropSnd.NumeralRule.HistoryTableReadout
import PropSnd.NumeralRule.PositiveHistoryReindexArithmetic
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code
set_option maxRecDepth 2048
set_option maxHeartbeats 150000
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

open PropSnd.NumeralRule.WitnessTable

/-- Cross-input functionality, not merely uniqueness at fixed s.
Both the paper's A(b) and bounded majorants A(b,g) should instantiate
this interface; dependence on the input cap is not allowed here. -/
def HistoryMajorantSingle (A : Semisentence ℒₒᵣ 4) : Prop :=
  ∀ b g a a' s t : V, Semiformula.Evalbm V ![b,g,a,s] A →
    Semiformula.Evalbm V ![b,g,a',t] A → a = a'

section
set_option allowUnsafeReducibility true
attribute [local irreducible] historyStep historyChoice growthSourceTable sourceCodingB Program.eval
set_option maxHeartbeats 1000000 in
theorem historyStep_single_across_caps {U : V → Prop}
    (ind : (expanded U).toStruc ⊧ PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB)
    (base : Semisentence ℒₒᵣ 2) (A : Semisentence ℒₒᵣ 4)
    (single : HistoryMajorantSingle (V:=V) A) (s t c y y' : V)
    (hs : TraceStep U (historyStep base validFormula updateFormula A growthSourceTable) s c y)
    (ht : TraceStep U (historyStep base validFormula updateFormula A growthSourceTable) t c y') :
    y = y' := by
  obtain ⟨p,w,k,b,e,K,B,E,j,v,z,g,a,hc,hy,hE,hp,hb,hJ,hK,hz,hg,ha,hB⟩ :=
    (historyStep_read U base validFormula updateFormula A growthSourceTable s c y).mp hs
  obtain ⟨p',w',k',b',e',K',B',E',j',v',z',g',a',hc',hy',he',hp',hb',hJ',hK',hz',hg',ha',hB'⟩ :=
    (historyStep_read U base validFormula updateFormula A growthSourceTable t c y').mp ht
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := historyState_inj (hc.symm.trans hc')
  obtain ⟨rfl,rfl⟩ := historyChoice_unique U base validFormula updateFormula k b w p j j' v v' hJ hJ'
  have zk : z=z' := by
    obtain ⟨q,_,uniq⟩ := growthSourceTable_exists_unique ind b
    exact (uniq _ hz).trans (uniq _ hz').symm
  subst z'
  have gg : g=g' := growthLeast_unique U hg hg'
  subst g'
  have aa : a=a' := single b g a a' s t ha ha'
  subst a'
  simp only [hy,hy',hE,he',hB,hB',hK,hK']
end

/-- Different input caps agree on every common history state when they
start from exactly the same packed initial state. This uses arithmetic
induction on the equality of entries, not induction over U. -/
theorem historyWalk_common_prefix {U : V → Prop}
    (ind : (expanded U).toStruc ⊧ PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB)
    (base : Semisentence ℒₒᵣ 2) (A : Semisentence ℒₒᵣ 4)
    (single : HistoryMajorantSingle (V:=V) A) (s t q h h' : V)
    (hs : TraceWalk U (historyStep base validFormula updateFormula A growthSourceTable) s q h)
    (ht : TraceWalk U (historyStep base validFormula updateFormula A growthSourceTable) t q h') :
    ∀ i < len h, i < len h' → nth h i = nth h' i := by
  apply paInd
  · arith_def
  · intro _ _
    exact hs.2.1.trans ht.2.1.symm
  · intro i ih hi hi'
    have H := ih ((lt_add_one _).trans hi) ((lt_add_one _).trans hi')
    exact historyStep_single_across_caps ind base A single s t (nth h i) _ _
      (hs.2.2 i hi) (H.symm ▸ ht.2.2 i hi')

/-- An earlier input cannot need more rows to reach its coverage bound
than a larger input, provided both are genuinely covered. -/
theorem historyWalk_length_mono {U : V → Prop}
    (ind : (expanded U).toStruc ⊧ PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB)
    (base : Semisentence ℒₒᵣ 2) (A : Semisentence ℒₒᵣ 4)
    (single : HistoryMajorantSingle (V:=V) A) (s t q h h' j : V) (st : s ≤ t)
    (hs : TraceWalk U (historyStep base validFormula updateFormula A growthSourceTable) s q h)
    (ht : TraceWalk U (historyStep base validFormula updateFormula A growthSourceTable) t q h')
    (hj : j+1 = len h') (hjcover : t ≤ stateB (nth h' j)) :
    len h ≤ len h' := by
  apply le_of_not_gt
  intro H
  have hh : j+1 < len h := hj.symm ▸ H
  have jq : j < len h := (lt_add_one _).trans hh
  have jq' : j < len h' := hj ▸ lt_add_one j
  have he := historyWalk_common_prefix ind base A single s t q h h' hs ht j jq jq'
  have step := (historyStep_read U base validFormula updateFormula A growthSourceTable s _ _).mp (hs.2.2 j hh)
  obtain ⟨p,w,k,b,e,K,B,E,i,v,z,g,a,hc,hy,hE,hp,hb,_⟩ := step
  have hc' : nth h' j = historyState p w k b e := he.symm.trans hc
  rw [hc',stateB,historyState] at hjcover
  simp only [pi₁_pair,pi₂_pair] at hjcover
  exact hb.not_ge (st.trans hjcover)

/-- A terminal table selected by one trace is literally the outgoing
table of a longer trace when that longer trace continues from this
same state. This does not require equality of the two input caps. -/
theorem historyStep_terminal_table {U : V → Prop}
    (base : Semisentence ℒₒᵣ 2) (A : Semisentence ℒₒᵣ 4)
    (t p w k b e j v y : V)
    (hc : Semiformula.Eval (expanded U) ![k,b,w,p,j,v] Empty.elim
      (historyChoice base validFormula updateFormula))
    (h : TraceStep U (historyStep base validFormula updateFormula A growthSourceTable)
      t (historyState p w k b e) y) :
    incomingV y = v ∧ stateK y = updateP.eval ⟪k,⟪b,v⟫⟫ := by
  obtain ⟨p',w',k',b',e',K,B,E,j',v',z,g,a,hq,hy,hE,hp,hb,hC,hK,_⟩ :=
    (historyStep_read U base validFormula updateFormula A growthSourceTable t _ y).mp h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := historyState_inj hq
  obtain ⟨rfl,rfl⟩ := historyChoice_unique U base validFormula updateFormula k b w p j j' v v' hc hC
  rw [hy,hE]
  simp [incomingV,stateK,stateE,historyState,historyEvidence,hK]

theorem historyStep_retains_entries {U : V → Prop}
    (base : Semisentence ℒₒᵣ 2) (A : Semisentence ℒₒᵣ 4) (s c y : V)
    (h : TraceStep U (historyStep base validFormula updateFormula A growthSourceTable) s c y) :
    len (stateK c) ≤ len (stateK y) ∧
    ∀ i < len (stateK c), nth (stateK y) i = nth (stateK c) i := by
  obtain ⟨p,w,k,b,e,K,B,E,j,v,z,g,a,rfl,rfl,hE,hp,hb,hc,hK,_⟩ :=
    (historyStep_read U base validFormula updateFormula A growthSourceTable s c y).mp h
  simpa [stateK,historyState,hK] using update_keeps_prefix k b v

/-- Internal retention from any earlier incoming state to any later
incoming state, including through a nonstandard number of transitions.
It needs neither terminal selection nor positivity. -/
theorem historyWalk_retains_entries {U : V → Prop}
    (base : Semisentence ℒₒᵣ 2) (A : Semisentence ℒₒᵣ 4) (s q h : V)
    (H : TraceWalk U (historyStep base validFormula updateFormula A growthSourceTable) s q h)
    (j : V) :
    ∀ i < len h, j ≤ i → len (stateK (nth h j)) ≤ len (stateK (nth h i)) ∧
      ∀ r < len (stateK (nth h j)), nth (stateK (nth h i)) r = nth (stateK (nth h j)) r := by
  apply paInd
  · unfold stateK
    arith_def
  · intro _ hj
    have he : j=0 := le_antisymm hj (zero_le _)
    subst j
    exact ⟨le_rfl,fun _ _ => rfl⟩
  · intro i ih hi hj
    rcases lt_or_eq_of_le hj with lt | he
    · have h0 := ih ((lt_add_one _).trans hi) (lt_succ_iff_le.mp lt)
      have hn := historyStep_retains_entries base A s _ _ (H.2.2 i hi)
      exact ⟨h0.1.trans hn.1,fun r hr => (hn.2 r (hr.trans_le h0.1)).trans (h0.2 r hr)⟩
    · subst j
      exact ⟨le_rfl,fun _ _ => rfl⟩


theorem update_retains_hasEntry {k b v i : V} (h : hasEntry k i) :
    hasEntry (updateP.eval ⟪k,⟪b,v⟫⟫) i := by
  obtain ⟨r,hr,hr'⟩ := h
  have p := update_keeps_prefix k b v
  exact ⟨r,hr.trans_le p.1,(p.2 r hr).trans hr'⟩

/-- Both literal table decisions at any sentence i ≤ s occur in the
longer trace's terminal extended premise list. This is persistence of
selected *syntax*, not yet a consistency argument for that list. -/
theorem historyWalk_terminal_later_hasEntry {U : V → Prop}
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
    (hb : s ≤ b) (hb' : t ≤ b')
    (hc : Semiformula.Eval (expanded U) ![k,b,w,p,j,v] Empty.elim
      (historyChoice base validFormula updateFormula))
    (hc' : Semiformula.Eval (expanded U) ![k',b',w,p,j',v'] Empty.elim
      (historyChoice base validFormula updateFormula))
    (ha : a ≤ s) (hsa : Sent a) :
    hasEntry (updateP.eval ⟪k',⟪b',v'⟫⟫) (if bit v a = 1 then a else Code.neg a) ∧
    hasEntry (updateP.eval ⟪k',⟪b',v'⟫⟫) (if bit v' a = 1 then a else Code.neg a) := by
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
  refine ⟨?_, update_contains_sign k' b' v' a (ha.trans (st.trans hb')) hsa⟩
  rcases lt_or_eq_of_le ile with before | same
  · have next : i+1 ≤ i' := not_lt.mp (fun H => (lt_succ_iff_le.mp H).not_gt before)
    have next' : i+1 < len h' := next.trans_lt il'
    have walk : TraceStep U (historyStep base validFormula updateFormula A growthSourceTable)
        t (historyState p w k b e) (nth h' (i+1)) := hci ▸ ht.2.2 i next'
    have out := historyStep_terminal_table base A t p w k b e j v _ hc walk
    have keep := historyWalk_retains_entries base A t _ h' ht (i+1) i' il' next
    obtain ⟨r,hr,hr'⟩ := update_contains_sign k b v a (ha.trans hb) hsa
    apply update_retains_hasEntry
    have H : hasEntry (stateK (nth h' i')) (if bit v a = 1 then a else Code.neg a) := by
      rw [←out.2] at hr hr'
      exact ⟨r,hr.trans_le keep.1,(keep.2 r hr).trans hr'⟩
    simpa [he',stateK,historyState] using H
  · have sameState : historyState p w k b e = historyState p w k' b' e' :=
      hci.symm.trans (same.symm ▸ he')
    have fields := historyState_inj sameState
    rcases fields with ⟨_,_,rfl,rfl,rfl⟩
    obtain ⟨_,rfl⟩ := historyChoice_unique U base validFormula updateFormula k b w p j j' v v' hc hc'
    exact update_contains_sign k b v a (ha.trans hb) hsa

end PropSnd.NumeralRule.PositiveHistory
