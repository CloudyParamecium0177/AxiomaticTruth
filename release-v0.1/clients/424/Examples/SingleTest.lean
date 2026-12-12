import PropSnd.Rigidity.SingleTest

namespace PropSnd.PublicExamples
open LO LO.FirstOrder LO.FirstOrder.Arithmetic

open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Witness PropSnd.NumeralRule PositiveHistory NativeExistential
open PropSnd.Rigidity.SingleTest
open scoped LO.FirstOrder.Arithmetic

/-- Only the specified test family, and only under standard non-hitting. -/
theorem rigidity_independent_of_typing (f : Program) (std : ∀ n : ℕ, f.eval n ≠ 1) :
    (theory false ⊢ rigiditySentence (transform f)) ↔
    (theory true ⊢ rigiditySentence (transform f)) := by
  rw [rigidity_iff f std false, rigidity_iff f std true, no_hit_iff, no_hit_iff]

#print axioms PropSnd.Rigidity.SingleTest.counterexample_iff

#print axioms rigidity_independent_of_typing
end PropSnd.PublicExamples
