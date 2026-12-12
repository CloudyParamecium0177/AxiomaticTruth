import PropSnd.Witness.EraseVacuousObject

/-! Paper II, Appendix A: arithmetic sentences are unchanged by the
vacuity-erasing interpretation of the closed-term source with full REG. -/
namespace PropSnd.Witness.EraseVacuous
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Witness

theorem arithmeticTransferTerm (σ : Sentence ℒₒᵣ) (h : CT0 ⊢ lift σ) :
    CTtermMinusNV + {sndH} + {regSentence} ⊢ lift σ := by
  simpa only [substT_lift] using interpretCT0Term _ h

end PropSnd.Witness.EraseVacuous
