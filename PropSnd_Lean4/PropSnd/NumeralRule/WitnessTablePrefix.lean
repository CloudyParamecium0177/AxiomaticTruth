import PropSnd.NumeralRule.WitnessTable

namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert
open Code

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

local instance : Language.DefinableFunction₃ ℒₒᵣ (scanSteps (V := V)) := by
  unfold scanSteps
  arith_def

theorem scan_keeps_prefix (k v : V) : ∀ n, len k ≤ len (π₁ (scanSteps k v n)) ∧
    ∀ a < len k, nth (π₁ (scanSteps k v n)) a = nth k a := by
  apply paInd
  · arith_def
  · simp
  · intro n ih
    rw [scanSteps_recurrence]
    split
    · split
      · split <;> simp only [pi₁_pair, len_concat]
        all_goals
          refine ⟨ih.1.trans (le_of_lt (lt_add_one _)), fun a ha => ?_⟩
          rw [concat_nth_lt _ _ (lt_of_lt_of_le ha ih.1)]
          exact ih.2 a ha
      · simp only [pi₁_pair,len_concat]
        refine ⟨ih.1.trans (le_of_lt (lt_add_one _)), fun a ha => ?_⟩
        rw [concat_nth_lt _ _ (lt_of_lt_of_le ha ih.1)]
        exact ih.2 a ha
    · exact ih

private theorem appKeeps (k t : V) : ∀ n, ∀ a < len k,
    nth (appendPart k t n) a = nth k a := by
  apply paInd
  · arith_def
  · simp
  · intro n ih a ha
    rw [append_succ, concat_nth_lt _ _ (by
      rw [len_append]
      exact ha.trans_le (show len k ≤ len k + n from le_self_add))]
    exact ih a ha

/-- Every entry of the supplied finite theory survives in the same order
and at the same index in the actual updated list. -/
theorem update_keeps_prefix (k b v : V) : len k ≤ len (updateP.eval ⟪k,⟪b,v⟫⟫) ∧
    ∀ a < len k, nth (updateP.eval ⟪k,⟪b,v⟫⟫) a = nth k a := by
  rw [updateP_eval]
  obtain ⟨hl,hp⟩ := scan_keeps_prefix k v (b+1)
  constructor
  · rw [len_append]
    exact hl.trans le_self_add
  · intro a ha
    rw [appKeeps _ _ _ _ (ha.trans_le hl)]
    exact hp a ha

end PropSnd.NumeralRule.WitnessTable
