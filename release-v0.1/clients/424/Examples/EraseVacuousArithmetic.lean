import PropSnd.Witness.EraseVacuousArithmetic

namespace PropSnd.PublicExamples
open LO LO.FirstOrder LO.FirstOrder.Arithmetic

open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Witness PropSnd.Witness.EraseVacuous

/-- Unlike the unqualified CT₀ consistency client, this transfer uses REG. -/
theorem erase_term_contrapositive (σ : Sentence ℒₒᵣ)
    (h : ¬ CTtermMinusNV + {sndH} + {regSentence} ⊢ lift σ) : ¬ CT0 ⊢ lift σ :=
  fun p => h (arithmeticTransferTerm σ p)

#print axioms erase_term_contrapositive
end PropSnd.PublicExamples
