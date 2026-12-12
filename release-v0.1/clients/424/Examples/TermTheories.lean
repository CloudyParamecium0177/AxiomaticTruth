import PropSnd.Hilbert.TermTheories

namespace PropSnd.PublicExamples
open LO LO.FirstOrder LO.FirstOrder.Arithmetic

open PropSnd.Arithmetic.Object PropSnd.Hilbert.Object

/-- A restricted regularity *hypothesis* is still present. -/
theorem eq_regularities (φ : Sentence L) :
    (CTtermR ⊢ φ) ↔ (CTtermA ⊢ φ) :=
  (Entailment.Equiv.iff.mp CTtermR_equiv_CT0term φ).trans
    (Entailment.Equiv.iff.mp CTtermA_equiv_CT0term φ).symm

#print axioms eq_regularities
end PropSnd.PublicExamples
