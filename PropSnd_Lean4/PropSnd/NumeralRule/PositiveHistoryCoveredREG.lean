import PropSnd.NumeralRule.PositiveHistoryCoveredCT0
import PropSnd.NumeralRule.CountableCofinalRegularity

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code WitnessTable WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem historyExtended_CT0REG_of_coverage {U : V → Prop}
    (ct : (expanded U).toStruc ⊧* CT0)
    (cl : Clauses U) (θ : ThetaInduction U)
    (ind : (expanded U).toStruc ⊧ PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB)
    (A : Semisentence ℒₒᵣ 4) (single : HistoryMajorantSingle (V:=V) A)
    (p w k b z : V) (hw : Sent w) (hk : ∀ i < len k, Sent (nth k i))
    (entry : hasEntry k (signedPrefix p z)) (truePrefix : U (signedPrefix p z))
    (cover : ∀ t, p ≤ t → Nonempty (CoveredHistory U A t p w k b)) :
    (expanded (historyExtended U A p w k b)).toStruc ⊧* CT0 ∧
    Simul.Reg (historyExtended U A p w k b) := by
  have Utyped := (models_typing U).mp (ct.models_set (Or.inl (Or.inr (Set.mem_singleton _))))
  exact ⟨historyExtended_CT0_of_coverage ct cl θ ind A single p w k b z hw hk entry truePrefix cover,
    ordinaryImpClosed_reg (historyExtended_impClosed_of_coverage Utyped cl θ ind A single
      p w k b z hw hk entry truePrefix cover)⟩

end PropSnd.NumeralRule.PositiveHistory
