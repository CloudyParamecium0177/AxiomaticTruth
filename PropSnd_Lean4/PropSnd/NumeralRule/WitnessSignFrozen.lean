import PropSnd.NumeralRule.WitnessSignScan

namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1500000

/-- Once signed, switch candidate witness tuples without changing any
signed premise or the exact number of witness slots. -/
theorem scanSteps_signed_frozen (k z w w' : V) : ∀ n,
    π₁ (scanSteps k ⟪z,w⟫ n) = π₁ (scanSteps k ⟪z,w'⟫ n) ∧
      π₂ (π₂ (scanSteps k ⟪z,w⟫ n)) = π₂ (π₂ (scanSteps k ⟪z,w'⟫ n)) := by
  classical
  apply paInd
  · unfold scanSteps
    arith_def
  · simp
  · intro n ih
    rw [scanSteps_recurrence,scanSteps_recurrence]
    simp only [pi₁_pair,pi₂_pair]
    split
    · split
      · split <;> simp [ih.1,ih.2]
      · simp [ih.1,ih.2]
    · exact ih

theorem scanSteps_sparse_count (k v : V) : ∀ n,
    len (π₁ (π₂ (scanSteps k v n))) = π₂ (π₂ (scanSteps k v n)) := by
  classical
  apply paInd
  · unfold scanSteps
    arith_def
  · simp
  · intro n ih
    rw [scanSteps_recurrence]
    split
    · split
      · split <;> simp [ih]
      · simpa using ih
    · exact ih

open private tableBound_eval from PropSnd.NumeralRule.PositiveHistoryEta
open private bitAt_zero from PropSnd.NumeralRule.WitnessSignScan
/-- A compatible length is the only remaining format obligation after
canonical signing. This is not a consistency claim about the added
instances. -/
theorem signed_tuple_valid {k b z w w' : V}
    (hz : z < Exp.exp (b+1)) (hcan : ∀ i < b+1, ¬Sent i → i∉z)
    (hw : len w' = π₂ (π₂ (scanSteps k ⟪z,w⟫ (b+1)))) :
    validP.eval ⟪k,⟪b,⟪z,w'⟫⟫⟫ = 1 := by
  rw [validP_character]
  simp only [pi₁_pair,pi₂_pair]
  rw [tableBound_eval,Program.eval_arg]
  refine ⟨hz,?_, hw.trans (scanSteps_signed_frozen k z w w' _).2⟩
  intro i hi hn
  exact (bitAt_zero z i).mpr (hcan i (lt_succ_iff_le.mpr hi) hn)

end PropSnd.NumeralRule.WitnessTable
