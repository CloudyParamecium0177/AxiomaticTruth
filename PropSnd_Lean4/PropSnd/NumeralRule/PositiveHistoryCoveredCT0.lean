import PropSnd.NumeralRule.PositiveHistoryCoveredClauses
import PropSnd.NumeralRule.CountableCofinalModel
import PropSnd.NumeralRule.PositiveHistoryFullInduction

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code WitnessTable WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem historyExtended_sign_tables_seed {U : V → Prop}
    (cl : Clauses U) (θ : ThetaInduction U)
    (ind : (expanded U).toStruc ⊧ PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB)
    (A : Semisentence ℒₒᵣ 4) (single : HistoryMajorantSingle (V:=V) A)
    (p w k b z : V) (hw : Sent w) (entry : hasEntry k (signedPrefix p z))
    (truePrefix : U (signedPrefix p z))
    (cover : ∀ t, p ≤ t → Nonempty (CoveredHistory U A t p w k b)) :
    ∀ B : V, ∃ v, ∀ e ≤ B, Sent e → (historyExtended U A p w k b e ↔ bit v e = 1) := by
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

/-- Full actual typed CT₀ endpoint *conditional on arithmetic coverage*.
No REG is inferred by this theorem. -/
theorem historyExtended_CT0_of_coverage {U : V → Prop}
    (ct : (expanded U).toStruc ⊧* CT0)
    (cl : Clauses U) (θ : ThetaInduction U)
    (ind : (expanded U).toStruc ⊧ PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB)
    (A : Semisentence ℒₒᵣ 4) (single : HistoryMajorantSingle (V:=V) A)
    (p w k b z : V) (hw : Sent w) (hk : ∀ i < len k, Sent (nth k i))
    (entry : hasEntry k (signedPrefix p z)) (truePrefix : U (signedPrefix p z))
    (cover : ∀ t, p ≤ t → Nonempty (CoveredHistory U A t p w k b)) :
    (expanded (historyExtended U A p w k b)).toStruc ⊧* CT0 := by
  have Utyped := (models_typing U).mp (ct.models_set (Or.inl (Or.inr (Set.mem_singleton _))))
  refine actual_CT0_of_clauses_and_codes
    (historyExtended_clauses_of_coverage cl θ ind A single p w k b z hw hk entry truePrefix cover)
    ?_ (merged_bounded_entries (raw_bounded_truth_table_CT0 ct) (historyExtended_off A p w k b)
      (historyExtended_sign_tables_seed cl θ ind A single p w k b z hw entry truePrefix cover))
  intro e h
  by_contra hs
  exact hs (Utyped _ ((historyExtended_off A p w k b e hs).mp h))

end PropSnd.NumeralRule.PositiveHistory
