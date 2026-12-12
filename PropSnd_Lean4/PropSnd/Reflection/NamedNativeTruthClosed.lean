import PropSnd.Reflection.NamedNativeTruthChartReadout
import PropSnd.Reflection.FoundationShiftFixedScope
import PropSnd.NumeralRule.NativeClosedByInstantiation

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.Hilbert
open PropSnd.NumeralRule.NamedEncode
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

open private subFormulaTest from PropSnd.Arithmetic.Legality in
/-- Literal closedness is retained by the concrete old-to-native encoder
and the concrete native-to-old decoder. -/
theorem named_native_roundtrip_sent {p : V} (h : Sent p) :
    Sent (foundationEnvFormula 0 (encodeFormula p)) := by
  intro x r
  apply subFormulaTest _ _ _
  apply Or.inl
  by_cases ho : ∃ i : V, x=i*2+1
  · obtain ⟨i,rfl⟩ := ho
    exact foundationEnvFormula_shiftFixed_noOdd _ 0 0 i (encode_signed p).1
      (encodeFormula_closed_shift h) (by simp) (by simp [FinalBoundEnv]) (by simp)
  · exact foundationEnvFormula_nonfree _ (encode_signed p).1.isUFormula 0 x
      (fun i he => ho ⟨i,he⟩)
      (fun i => by simp [nth_lt_len (show len (0:V) ≤ i by simp)])

end PropSnd.Reflection
