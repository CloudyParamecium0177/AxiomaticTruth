import PropSnd.NumeralRule.NamedTermEncodeArity
import PropSnd.Definability.CanonicalTermValue

namespace PropSnd.NumeralRule.NamedEncode
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic
open PropSnd.Definability
open PropSnd.Definability.CanonicalTermValue (value value_add valueDefined)
open scoped LO.FirstOrder.Arithmetic
set_option maxHeartbeats 1500000
noncomputable section
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem nativeZero_eq : (nativeZero : V) = 𝟎 := (coe_zero_eq (V:=V)).symm
theorem nativeOne_eq : (nativeOne : V) = 𝟏 := (coe_one_eq (V:=V)).symm

/-- This is literal code equality, not merely equality of values.
The existing successorNumeral differs from the Foundation default numeral. -/
theorem encode_numeral (a : V) : encodeTerm (Code.num a) = successorNumeral a := by
  letI : 𝚺₁-Function₁ (successorNumeral : V → V) := succNum_defined.to_definable
  induction a using paInd
  · unfold Code.num Code.shift
    arith_def
  case z => simp [Code.num,nativeZero_eq]
  case step a ih =>
    have h : Code.num (a+1) = Code.succ (Code.num a) := Code.shift_succ a _
    rw [h,encode_succ,ih,successorNumeral_succ,nativeOne_eq]

theorem standardNativeValue (b f a : V) : value b f (numeral a) = a := by
  letI : 𝚺₁-Function₃ (fun t b f : V => value b f t) := valueDefined.to_definable
  induction a using paInd
  · letI : Language.DefinableFunction₁ ℒₒᵣ (numeral : V → V) := fromSigma
    letI : Language.DefinableFunction₃ ℒₒᵣ (fun t b f : V => value b f t) := fromSigma
    exact Language.DefinableRel.comp (P := Eq)
      (Language.DefinableFunction₃.comp (F := fun t b f => value b f t)
        (Language.DefinableFunction₁.comp (F := numeral) (Language.DefinableFunction.projection 0))
        (Language.DefinableFunction.const b) (Language.DefinableFunction.const f))
      (Language.DefinableFunction.projection 0)
  case z => simp
  case step a ih =>
    rcases zero_or_succ a with rfl | ⟨c,h⟩
    · simp
    · have ha : 0 < a := by rw [h]; exact (zero_le c).trans_lt (lt_add_one c)
      rw [numeral_succ_pos ha,value_add _ _ _ _ (numeral_uterm a) ((one_semiterm (V:=V) (n:=0)).isUTerm),ih]
      simp

/-- Numeral convention agreement at the arithmetic value, explicitly not code agreement. -/
theorem encodedStandardValue (b f a : V) : value b f (encodeTerm (Code.num a)) = value b f (numeral a) := by
  simp [encode_numeral,standardNativeValue]

end
end PropSnd.NumeralRule.NamedEncode
