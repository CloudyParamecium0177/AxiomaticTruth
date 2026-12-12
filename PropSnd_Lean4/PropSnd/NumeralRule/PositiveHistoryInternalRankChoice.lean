import PropSnd.NumeralRule.PositiveHistoryInternalRankSignScan
import PropSnd.NumeralRule.WitnessTupleInternalRankChoice
import PropSnd.NumeralRule.PositiveHistoryMatrixTruth

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.WitnessTable
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Actual source choice at each internal rank, with exactly one rank lost.
The witness is one coded valid table, not a family of witnesses at standard
ranks, and comes from the exact lexical signs and tuple witness programs. -/
theorem historySuccess_of_internalSuccessorConsistency {T : V → Prop}
    (cl : Clauses T) (θ : ThetaInduction T) (j k bound out : V)
    (hk : ∀ i < len k, Sent (nth k i)) (hw : Sent out)
    (h : ¬T (Internal.atCode vectorNamedProvability (j+1) k out)) :
    T (exQ 1 (historyMatrix vectorNamedProvability validFormula updateFormula k bound out j)) := by
  obtain ⟨z,hz,hcan,hs⟩ := rankSignScan cl θ (j+1) k (bound+1) 0 out hw h
  obtain ⟨v,hv,hvCons⟩ := internalTupleChoice_actual cl θ j k bound z out hk hz hcan hw hs
  have legal := sent_ex (historyMatrix_only vectorNamedProvability validFormula updateFormula k bound out j)
  apply (((wclauses_num_iff T).mpr cl).truth_exQ witnessClass_num legal).mpr
  exact ⟨num v,⟨v,rfl⟩,(historyMatrix_truth cl θ vectorNamedProvability k bound out j v).mpr ⟨hv,hvCons⟩⟩

/-- Literally negated source Ω at the successor feeds the compiled
existential history test, with no index reinterpretation. -/
theorem historySuccess_of_internalOmega {T : V → Prop}
    (cl : Clauses T) (θ : ThetaInduction T) (j k bound out : V)
    (hk : ∀ i < len k, Sent (nth k i)) (hw : Sent out)
    (h : T (Code.neg (Internal.atCode vectorNamedProvability (j+1) k out))) :
    T (exQ 1 (historyMatrix vectorNamedProvability validFormula updateFormula k bound out j)) :=
  historySuccess_of_internalSuccessorConsistency cl θ j k bound out hk hw
    ((cl.neg _ (Internal.sent_atCode _ _ _ _)).mp h)

end PropSnd.NumeralRule.PositiveHistory
