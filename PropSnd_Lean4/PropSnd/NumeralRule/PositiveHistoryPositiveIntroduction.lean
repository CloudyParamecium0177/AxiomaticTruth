import PropSnd.NumeralRule.NativeFixedNormalizeInstance
import PropSnd.NumeralRule.WitnessVectorDeduction
import PropSnd.NumeralRule.Interpretation
import PropSnd.NumeralRule.WitnessTupleActualPrepend

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.Hilbert
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open PropSnd.Definability NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance positiveIntroductionDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
open private encode_ex encode_or from PropSnd.NumeralRule.NativeFixedFormulaQuote in
theorem vector_positive_intro (K x p q a : V) :
    VBase K (imp (replace x (num a) q) (Code.or p (exQ x q))) := by
  let P : Bootstrapping.Formula V ℒₒᵣ := ⟨encodeFormula p,(encode_signed p).1⟩
  let Q := oneMatrix x q
  have hEx : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ Q.subst ![SNum a] ➝ ∃' Q := by
    apply Nonempty.intro
    change (𝗣𝗔 : ArithmeticTheory).internalize V ⊢! ∼(Q.subst ![SNum a]) ⋎ (∃' Q)
    apply TDerivation.or
    apply TDerivation.ex' (φ:=Q) (t:=SNum a) (H:=by simp)
    exact TDerivation.em (Q.subst ![SNum a])
  have hOr : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ (∃' Q) ➝ P ⋎ (∃' Q) := or₂!
  have h := (tprovable_iff_provable (V:=V) (L:=ℒₒᵣ) (T:=𝗣𝗔)).mp (C!_trans hEx hOr)
  apply (vector_base_iff _ _).mpr
  change FinitePAProof.Provable _ (encodeFormula (imp (replace x (num a) q) (Code.or p (exQ x q))))
  rw [encode_imp,(encode_signed _).2.2,encode_or,encode_ex,←instantiate_encodeFormula]
  obtain ⟨d,hd⟩ := h
  exact ⟨d,FinitePAProof.native_PA_proof_in_extension hd⟩

open private body body_instance closedCritical from PropSnd.NumeralRule.Interpretation in
theorem vector_positive_fresh_intro (i K w m : V) :
    VBase K (imp (body vectorNamedProvability K w (num m)
                    (Internal.template vectorNamedProvability i K))
      (Internal.atCode vectorNamedProvability (i+1) K w)) := by
  rw [←body_instance _ _ _ _ _ (Internal.only_template vectorNamedProvability K i)]
  have e : Internal.atCode vectorNamedProvability (i+1) K w =
      Code.or (Internal.atCode vectorNamedProvability i K w)
        (exQ 1 (body vectorNamedProvability K w (variableTerm 1)
          (Internal.template vectorNamedProvability i K))) := by
    unfold Internal.atCode
    rw [Internal.template_succ,sub_or,closedCritical]
  rw [e]
  exact vector_positive_intro _ _ _ _ _

end
end PropSnd.NumeralRule.PositiveHistory
