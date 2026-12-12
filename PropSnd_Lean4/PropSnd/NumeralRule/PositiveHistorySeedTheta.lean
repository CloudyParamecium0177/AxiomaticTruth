import PropSnd.NumeralRule.PositiveHistoryExtended
import PropSnd.NumeralRule.PositiveHistoryPrefixProjection
import PropSnd.NumeralRule.WitnessVectorConflict

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code WitnessTable WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Any actual terminal choice contains all initial premises in its
updated premise list, not merely their abstract consequences. -/
theorem CoveredHistory.retains_seed {U : V → Prop} {A : Semisentence ℒₒᵣ 4}
    {t p w k b : V} (cov : CoveredHistory U A t p w k b) {a : V}
    (ha : hasEntry k a) :
    hasEntry (updateP.eval ⟪cov.termK,⟪cov.termB,cov.table⟫⟫) a := by
  obtain ⟨i,hi,he⟩ := ha
  have lt : cov.index < len cov.trace := cov.last ▸ lt_add_one _
  obtain ⟨hL,hE⟩ := historyWalk_retains_entries vectorNamedProvability A t _ cov.trace cov.walk
    0 cov.index lt (zero_le _)
  rw [cov.walk.2.1,cov.state] at hL hE
  simp only [stateK,historyState,pi₁_pair,pi₂_pair] at hL hE
  apply update_retains_hasEntry
  exact ⟨i,hi.trans_le hL,(hE i hi).trans he⟩

/-- A covering terminal choice cannot reverse an earlier source sign
encoded in the initial literal conjunction, even for an internal
nonstandard prefix. This uses native level-zero consistency. -/
theorem CoveredHistory.preserves_source_prefix {U : V → Prop} {A : Semisentence ℒₒᵣ 4}
    {t p w k b : V} (cl : Clauses U) (θ : ThetaInduction U)
    (cov : CoveredHistory U A t p w k b) (pt : p ≤ t) (hw : Sent w) (z : V)
    (entry : hasEntry k (signedPrefix p z)) (truePrefix : U (signedPrefix p z))
    {a : V} (ap : a < p) (ha : Sent a) : U a ↔ bit cov.table a = 1 := by
  have hseed := vector_literal_of_prefix_entry (cov.retains_seed entry) ap ha
  have htab := vector_base_of_entry (update_contains_sign cov.termK cov.termB cov.table a
    (ap.le.trans (pt.trans cov.covers)) ha)
  have hsource := (truth_signedPrefix_bits cl θ p z).mp truePrefix a ap ha
  have no := historyChoice_no_target cl θ cov.termK cov.termB w p cov.rank cov.table hw cov.choice
  rw [literal_eval] at hseed
  constructor
  · intro hU
    by_contra ht
    rw [if_pos (hsource.mp hU)] at hseed
    rw [if_neg ht] at htab
    exact no (vector_base_of_opposite_proofs hseed htab)
  · intro ht
    by_contra hU
    rw [if_neg (fun H => hU (hsource.mpr H))] at hseed
    rw [if_pos ht] at htab
    exact no (vector_base_of_opposite_proofs htab hseed)

theorem historyExtended_theta_seed {U : V → Prop}
    (ct : (expanded U).toStruc ⊧* CT0) (cl : Clauses U) (θ : ThetaInduction U)
    (ind : (expanded U).toStruc ⊧ PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB)
    (A : Semisentence ℒₒᵣ 4) (single : HistoryMajorantSingle (V:=V) A)
    (p w k b z : V) (hw : Sent w) (entry : hasEntry k (signedPrefix p z))
    (truePrefix : U (signedPrefix p z))
    (cover : ∀ t, p ≤ t → Nonempty (CoveredHistory U A t p w k b)) :
    ThetaInduction (historyExtended U A p w k b) := by
  apply theta_history_merge_CT0 ct (historyExtended_off A p w k b)
  intro B
  let t := max p B
  have ht : p ≤ t := le_max_left _ _
  obtain ⟨cov⟩ := cover t ht
  refine ⟨cov.table, ?_⟩
  intro s hs hsent
  by_cases hp : s < p
  · rw [historyExtended,if_pos (Or.inl hp)]
    exact cov.preserves_source_prefix cl θ ht hw z entry truePrefix hp hsent
  · obtain ⟨prev⟩ := cover s (le_of_not_gt hp)
    exact historyExtended_from_cover cl θ ind A single s t p w k b hw (le_of_not_gt hp)
      (hs.trans (le_max_right _ _)) hsent prev cov

end PropSnd.NumeralRule.PositiveHistory
