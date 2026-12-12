import PropSnd.NumeralRule.PositiveHistoryOut
import PropSnd.NumeralRule.PositiveHistorySeedTheta
import PropSnd.NumeralRule.DirectedSignedClauses
import PropSnd.NumeralRule.CountableCofinalTables

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code WitnessTable WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne

theorem historyWalk_entries_sent {U : V → Prop} (A : Semisentence ℒₒᵣ 4)
    (s p w k b h : V)
    (walk : TraceWalk U (historyStep vectorNamedProvability validFormula updateFormula A growthSourceTable)
      s (historyState p w k b 0) h)
    (hk : ∀ r < len k, Sent (nth k r)) :
    ∀ i < len h, ∀ r < len (stateK (nth h i)), Sent (nth (stateK (nth h i)) r) := by
  apply paInd
  · unfold stateK
    arith_def
  · intro _
    simpa [walk.2.1,stateK,historyState] using hk
  · intro i ih hi
    have before := ih ((lt_add_one _).trans hi)
    have h := (historyStep_read U vectorNamedProvability validFormula updateFormula A growthSourceTable
      s _ _).mp (walk.2.2 i hi)
    obtain ⟨p',w',k',b',e',K,B,E,j,v,z,g,a,hc,hy,_,_,_,_,hK,_⟩ := h
    rw [hc] at before
    rw [hy]
    simp only [stateK,historyState,pi₁_pair,pi₂_pair] at before ⊢
    rw [hK]
    exact update_sent k' v b' before

theorem CoveredHistory.out_entries_sent {U : V → Prop} {A : Semisentence ℒₒᵣ 4}
    {t p w k b : V} (cov : CoveredHistory U A t p w k b) (hk : ∀ i < len k, Sent (nth k i)) :
    ∀ i < len cov.out, Sent (nth cov.out i) := by
  have r := historyWalk_entries_sent A t p w k b cov.trace cov.walk hk cov.index (cov.last ▸ lt_add_one _)
  rw [cov.state] at r
  simp only [stateK,historyState,pi₁_pair,pi₂_pair] at r
  exact update_sent cov.termK cov.table cov.termB r

theorem historyExtended_clauses_and_sentImp_of_coverage {U : V → Prop}
    (cl : Clauses U) (θ : ThetaInduction U)
    (ind : (expanded U).toStruc ⊧ PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB)
    (A : Semisentence ℒₒᵣ 4) (single : HistoryMajorantSingle (V:=V) A)
    (p w k b z : V) (hw : Sent w) (hk : ∀ i < len k, Sent (nth k i))
    (entry : hasEntry k (signedPrefix p z)) (truePrefix : U (signedPrefix p z))
    (cover : ∀ t, p ≤ t → Nonempty (CoveredHistory U A t p w k b)) :
    Clauses (historyExtended U A p w k b) ∧
    (∀ a d, Sent a → Sent d → (𝗣𝗔 : ArithmeticTheory).Provable
      (PropSnd.NumeralRule.NamedEncode.encodeFormula (imp a d)) →
      historyExtended U A p w k b a → historyExtended U A p w k b d) := by
  let I := Σ t : {t : V // p ≤ t}, CoveredHistory U A t.val p w k b
  let K : I → V := fun i => i.2.out
  let P := signedUnion K
  haveI : Nonempty I := by
    obtain ⟨c⟩ := cover p le_rfl
    exact ⟨⟨⟨p,le_rfl⟩,c⟩⟩
  have legal : ∀ i j, j < len (K i) → Sent (nth (K i) j) := fun i => i.2.out_entries_sent hk
  have directed : DirectedEntries K := by
    intro i j
    let t := max i.1.val j.1.val
    have hp : p ≤ t := i.1.property.trans (le_max_left _ _)
    obtain ⟨cv⟩ := cover t hp
    refine ⟨⟨⟨t,hp⟩,cv⟩,?_⟩
    intro a h
    rcases h with hi | hj
    · exact i.2.out_retains ind single (le_max_left _ _) cv hi
    · exact j.2.out_retains ind single (le_max_right _ _) cv hj
  have cons : ∀ i, ¬ Level VBase 0 (K i) w := by
    intro i h
    exact historyChoice_no_target cl θ _ _ _ _ _ _ hw i.2.choice h.2
  have bit_of_cover (a : V) (ha : Sent a) (i : I) (ai : a ≤ i.1.val) :
      P a ↔ bit i.2.table a = 1 := by
    constructor
    · rintro ⟨j,hj⟩
      by_contra hn
      have hneg : hasEntry (K i) (Code.neg a) := by
        simpa only [if_neg hn] using update_contains_sign i.2.termK i.2.termB i.2.table a (ai.trans i.2.covers) ha
      obtain ⟨l,hl⟩ := directed i j
      exact cons l ⟨hw, vector_base_of_complementary_entries (hl _ (Or.inr hj)) (hl _ (Or.inl hneg))⟩
    · intro H
      have h := update_contains_sign i.2.termK i.2.termB i.2.table a (ai.trans i.2.covers) ha
      rw [if_pos H] at h
      exact ⟨i,h⟩
  have dec : ∀ a, Sent a → P a ∨ P (Code.neg a) := by
    intro a ha
    let t := max p a
    have pt : p ≤ t := le_max_left _ _
    obtain ⟨c⟩ := cover t pt
    let i : I := ⟨⟨t,pt⟩,c⟩
    let H := update_contains_sign c.termK c.termB c.table a ((le_max_right p a).trans c.covers) ha
    by_cases b : bit c.table a = 1
    · exact Or.inl ⟨i,by simpa only [if_pos b] using H⟩
    · exact Or.inr ⟨i,by simpa only [if_neg b] using H⟩
  have witness : ∀ x m, P (exQ x m) → ∃ d, P (replace x (num d) m) := by
    intro x m H
    let a := exQ x m
    obtain ⟨j,r,hr,eq⟩ := H
    have ha : Sent a := by
      change Sent (exQ x m)
      rw [← eq]
      exact legal j r hr
    let t := max p a
    have pt : p ≤ t := le_max_left _ _
    obtain ⟨c⟩ := cover t pt
    let i : I := ⟨⟨t,pt⟩,c⟩
    have hat : a ≤ i.1.val := le_max_right _ _
    have b := (bit_of_cover a ha i hat).mp ⟨j,r,hr,eq⟩
    exact ⟨_,i,update_contains_witness c.termK c.termB c.table a x m (hat.trans c.covers) ha rfl b⟩
  have cc : Clauses P := signedUnion_clauses K legal directed hw cons dec witness
  have he (a : V) (ha : Sent a) : historyExtended U A p w k b a ↔ P a := by
    let t := max p a
    have pt : p ≤ t := le_max_left _ _
    obtain ⟨c⟩ := cover t pt
    let i : I := ⟨⟨t,pt⟩,c⟩
    apply Iff.trans ?_ ((bit_of_cover a ha i (le_max_right _ _)).symm)
    by_cases hp : a < p
    · rw [historyExtended,if_pos (Or.inl hp)]
      exact c.preserves_source_prefix cl θ pt hw z entry truePrefix hp ha
    · obtain ⟨c₀⟩ := cover a (le_of_not_gt hp)
      exact historyExtended_from_cover cl θ ind A single a t p w k b hw (le_of_not_gt hp)
        (le_max_right _ _) ha c₀ c
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
  · intro l r hl hr
    have hs : Sent (eqn l r) := by intro x u; simp [hl x u,hr x u]
    rw [he _ hs]
    exact cc.atom _ _ hl hr
  · intro a ha
    rw [he _ (sentNeg _ ha),he _ ha]
    exact cc.neg _ ha
  · intro a d ha hd
    rw [he _ (sentAnd _ _ ha hd),he _ ha,he _ hd]
    exact cc.and _ _ ha hd
  · intro x m hm
    rw [he _ hm,cc.allQ _ _ hm]
    exact forall_congr' (fun a => (he _ (sentInstance hm a)).symm)

  · intro a d ha hd pr hs
    exact (he d hd).mpr (signedUnion_impClosed K legal directed hw cons dec a d hd pr ((he a ha).mp hs))

theorem historyExtended_clauses_of_coverage {U : V → Prop}
    (cl : Clauses U) (θ : ThetaInduction U)
    (ind : (expanded U).toStruc ⊧ PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB)
    (A : Semisentence ℒₒᵣ 4) (single : HistoryMajorantSingle (V:=V) A)
    (p w k b z : V) (hw : Sent w) (hk : ∀ i < len k, Sent (nth k i))
    (entry : hasEntry k (signedPrefix p z)) (truePrefix : U (signedPrefix p z))
    (cover : ∀ t, p ≤ t → Nonempty (CoveredHistory U A t p w k b)) :
    Clauses (historyExtended U A p w k b) :=
  (historyExtended_clauses_and_sentImp_of_coverage cl θ ind A single p w k b z hw hk entry truePrefix cover).1

theorem historyExtended_impClosed_of_coverage {U : V → Prop}
    (typed : ∀ p, U p → Sent p)
    (cl : Clauses U) (θ : ThetaInduction U)
    (ind : (expanded U).toStruc ⊧ PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB)
    (A : Semisentence ℒₒᵣ 4) (single : HistoryMajorantSingle (V:=V) A)
    (p w k b z : V) (hw : Sent w) (hk : ∀ i < len k, Sent (nth k i))
    (entry : hasEntry k (signedPrefix p z)) (truePrefix : U (signedPrefix p z))
    (cover : ∀ t, p ≤ t → Nonempty (CoveredHistory U A t p w k b)) :
    OrdinaryImpClosed (historyExtended U A p w k b) := by
  intro a d hd hImp hs
  have ha : Sent a := by
    by_contra hn
    exact hn (typed _ ((historyExtended_off A p w k b a hn).mp hs))
  exact (historyExtended_clauses_and_sentImp_of_coverage cl θ ind A single p w k b z hw hk entry truePrefix cover).2
    a d ha hd hImp hs

end PropSnd.NumeralRule.PositiveHistory
