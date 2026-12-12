import PropSnd.NumeralRule.WitnessTupleArithmetic

namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert
open PropSnd.NumeralRule.NamedEncode PropSnd.NumeralRule.WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic
noncomputable section
local instance : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def tupleZeroSentence : Sentence ℒₒᵣ := “0=0”

theorem tupleZero_PA : 𝗣𝗔 ⊢ tupleZeroSentence := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁))
    (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M _ _
  simp [tupleZeroSentence,models_iff]

theorem vector_tuple_zero (k t : V) : VBase k (exQ t (tupleZero t)) := by
  apply vector_exists_num (a:=0)
  have he : replace t (num 0) (tupleZero t) = eqn 0 0 := by simp [tupleZero,Code.num]
  rw [he,vector_base_iff]
  have hQ : encodeFormula (eqn (0:V) 0) = (⌜tupleZeroSentence⌝ : V) := by
    simp only [encodeFormula,formulaPair_eqn,pi₁_pair,encode_zero]
    rfl
  rw [hQ]
  obtain ⟨d,hd⟩ := (FinitePAProof.provable_empty _).mpr (tuple_arithmetic_proof tupleZero_PA (V:=V))
  exact ⟨d,hd.1,FinitePAProof.derivation_extend (fun _ h => (FinitePAProof.not_listed_empty _ h).elim) hd.2⟩

end
end PropSnd.NumeralRule.WitnessTable
