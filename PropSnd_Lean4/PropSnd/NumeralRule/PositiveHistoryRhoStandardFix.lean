import PropSnd.NumeralRule.PositiveHistoryRho

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
open private eq_nat_of_le from PropSnd.NumeralRule.PositiveHistoryVectorParity

/-- The same executable cutoff bit, if it has no standard hit, ensures
literal identity of the actual ρ on every standard input (including
non-sentence codes). The assumption is about this test, not another
provability predicate. -/
theorem rhoActual_fixed_standard (test : Program) (A : Semisentence ℒₒᵣ 4)
    (hNo : ∀ j : ℕ, test.eval (j : V) ≠ 1) (s : ℕ) :
    (rhoActual test A).eval (s : V) = (s : V) := by
  apply BoundedCutoff.retract_of_no_hit
  intro j hj
  obtain ⟨i,he⟩ := eq_nat_of_le s j hj
  rw [he]
  exact hNo i

#print axioms rhoActual_fixed_standard

end PropSnd.NumeralRule.PositiveHistory
