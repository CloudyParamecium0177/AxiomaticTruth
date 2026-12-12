import PropSnd.NumeralRule.WitnessTupleActualPrepend

namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1200000

private theorem sent_snoc {k w : V} (hk : ∀ i < len k, Sent (nth k i)) (hw : Sent w) :
    ∀ i < len (concat k w), Sent (nth (concat k w) i) := by
  intro i hi
  rw [len_concat] at hi
  rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hi | rfl
  · rw [concat_nth_lt _ _ hi]
    exact hk i hi
  · simpa using hw

theorem scan_signed_sent (k v : V) (hk : ∀ i < len k, Sent (nth k i)) :
    ∀ b, ∀ i < len (π₁ (scanSteps k v b)), Sent (nth (π₁ (scanSteps k v b)) i) := by
  classical
  apply paInd
  · unfold scanSteps
    arith_def
  · simpa only [scanSteps_zero,pi₁_pair] using hk
  · intro b ih
    rw [scanSteps_recurrence]
    split
    · rename_i hSent
      split
      · split <;> simp only [pi₁_pair]
        all_goals exact sent_snoc ih hSent
      · simp only [pi₁_pair]
        exact sent_snoc ih (sentNeg _ hSent)
    · exact ih

end
end PropSnd.NumeralRule.WitnessTable
