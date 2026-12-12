import PropSnd.NumeralRule.NamedNativeTerminal
namespace PropSnd.NumeralRule.NamedEncode
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem encode_doubleNeg (p : V) :
    encodeFormula (Code.neg (Code.neg p)) = encodeFormula p := by
  simp [encodeFormula,encodeComplement,formulaPair_neg]

/-- The actual witness scanner recognizes the right-hand existential.
This is not an equality of the original old literal sentence codes. -/
theorem encode_negAll_witnessEx (x p : V) :
    encodeFormula (Code.neg (Code.allQ x p)) = encodeFormula (Code.exQ x (Code.neg p)) := by
  simp [Code.exQ,encodeFormula,encodeComplement,formulaPair_neg,formulaPair_allQ]

end PropSnd.NumeralRule.NamedEncode
