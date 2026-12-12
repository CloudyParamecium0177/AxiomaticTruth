import PropSnd.Five.SatObject

namespace PropSnd.PublicExamples
open LO LO.FirstOrder LO.FirstOrder.Arithmetic

open PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Witness PropSnd.Five

/-- Two provability transfers for arithmetic sentences only. -/
theorem arith_reduct (ω : Semisentence ℒₒᵣ 1) (h : ω ∈ numTerm)
    (σ : Sentence ℒₒᵣ) : (CTminusW5 ω ⊢ lift σ) ↔ (CS5minus2 ⊢ lift2 σ) := by
  obtain ⟨toCT,toCS,fix1,fix2⟩ := theorem4_five h
  constructor
  · intro p; exact (fix2 σ) ▸ toCS _ p
  · intro p; exact (fix1 σ) ▸ toCT _ p

#print axioms arith_reduct
end PropSnd.PublicExamples
