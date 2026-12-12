import PropSnd.NumeralRule.PositiveHistorySeedTheta
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code WitnessTable WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- The same predicate recovers every (sentential) seed commitment,
not just the signed source prefix below the cutoff. -/
theorem historyExtended_accepts_seed {U : V → Prop}
    (cl : Clauses U) (θ : ThetaInduction U)
    (ind : (expanded U).toStruc ⊧ PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB)
    (A : Semisentence ℒₒᵣ 4) (single : HistoryMajorantSingle (V:=V) A)
    (p w k b z : V) (hw : Sent w) (entry : hasEntry k (signedPrefix p z))
    (truePrefix : U (signedPrefix p z))
    (cover : ∀ t, p ≤ t → Nonempty (CoveredHistory U A t p w k b))
    {a : V} (ha : Sent a) (seed : hasEntry k a) :
    historyExtended U A p w k b a := by
  let t := max p a
  have ht : p ≤ t := le_max_left _ _
  obtain ⟨cov⟩ := cover t ht
  have h := update_contains_sign cov.termK cov.termB cov.table a ((le_max_right p a).trans cov.covers) ha
  have sign : bit cov.table a = 1 := by
    by_contra hn
    rw [if_neg hn] at h
    exact historyChoice_not_complementary_entries cl θ _ _ _ _ _ _ _ hw cov.choice (cov.retains_seed seed) h
  by_cases ap : a < p
  · rw [historyExtended,if_pos (Or.inl ap)]
    exact (cov.preserves_source_prefix cl θ ht hw z entry truePrefix ap ha).mpr sign
  · obtain ⟨prev⟩ := cover a (le_of_not_gt ap)
    exact (historyExtended_from_cover cl θ ind A single a t p w k b hw (le_of_not_gt ap)
      (le_max_right _ _) ha prev cov).mpr sign

end PropSnd.NumeralRule.PositiveHistory
