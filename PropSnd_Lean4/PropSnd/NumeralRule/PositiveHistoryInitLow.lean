import PropSnd.NumeralRule.Interpretation
import PropSnd.NumeralRule.WitnessVectorJointLogic
import PropSnd.NumeralRule.NativeLowStep

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1900000
set_option maxRecDepth 2500
set_option allowUnsafeReducibility true
attribute [local irreducible] vectorNamedProvability Program.eval Internal.negPrefix Parity.pre

noncomputable local instance initLowDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PAInductionRecognizer.paDeltaOne

private theorem PA_to_vector {k p : V} (h : (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula p)) :
    VBase k p := by
  obtain ⟨d,hd⟩ := h
  exact (vector_base_iff k p).mpr ⟨d,FinitePAProof.native_PA_proof_in_extension hd⟩

open private form em_pair from PropSnd.NumeralRule.ParityNative
open private cmp_and from PropSnd.NumeralRule.ParityNativeIncompatible

private theorem vector_conj_projection (K x y : V) (b : Bool) :
    VBase K (Code.imp (Code.and x y) (if b then x else y)) := by
  let p := if b then x else y
  let S := insert (encodeFormula p) (∅:V)
  have H : (𝗣𝗔 : ArithmeticTheory).Derivable
      (insert (encodeComplement x) (insert (encodeComplement y) S)) := by
    apply Theory.Derivable.wk _ _ (em_pair p)
    · simp [S,form,(encode_signed x).2.1,(encode_signed y).2.1]
    · intro w hw
      cases b <;> simp [p,S] at hw ⊢ <;> tauto
  apply PA_to_vector
  rw [encode_imp,cmp_and]
  exact Theory.Derivable.toProvable (Theory.Derivable.or (Theory.Derivable.or H))

/-- The parity fold includes a leading literal equality; the low certificate
does not. This proves the ordinary implication rather than identifying the
different codes. -/
theorem vector_low_prefix_adjust (D : V) :
    ∀ j : V, VBase D (Code.imp (Internal.negPrefix vectorNamedProvability j D
      (Code.neg (Code.eqn 0 0))) (Parity.pre vectorNamedProvability D (j+1))) := by
  let bot : V := Code.neg (Code.eqn 0 0)
  let base := vectorNamedProvability
  have hsent : ∀ j : V, Sent (Internal.negPrefix base j D bot) := by
    apply paInd
    · unfold Internal.negPrefix; arith_def
    · rw [Internal.negPrefix_zero]; exact sentNeg _ (Internal.sent_atCode _ _ _ _)
    · intro i ih
      rw [Internal.negPrefix_succ]
      exact sentAnd _ _ ih (sentNeg _ (Internal.sent_atCode _ _ _ _))
  apply paInd
  · have hv : DefinedRel (VBase (V:=V)) vectorNamedProvability := ⟨fun v => by
      change Semiformula.Evalbm V v vectorNamedProvability ↔
        Semiformula.Evalbm V ![v 0,v 1] vectorNamedProvability
      rw [show ![v 0,v 1] = v from by funext i; match i with | ⟨0,_⟩ | ⟨1,_⟩ => rfl]⟩
    haveI : Language.DefinableRel ℒₒᵣ (VBase (V:=V)) := hv.to_definable
    exact Language.DefinableRel.comp (P := VBase)
      (Language.DefinableFunction.const D)
      (by unfold Internal.negPrefix Parity.pre Code.imp; arith_def)
  · rw [Internal.negPrefix_zero,Parity.pre_step,Parity.pre_zero,Parity.q_exact,FreeGenerator.atCode_eq]
    let u := Code.neg (Internal.atCode base 0 D bot)
    have hu : Sent u := sentNeg _ (Internal.sent_atCode _ _ _ _)
    change VBase D (Code.imp u (Code.and (eqn 0 0) u))
    apply (vector_base_deduction hu).mp
    refine vector_base_and ?_ (vector_base_axiom D u)
    apply PA_to_vector
    simpa only [Code.num,shift_zero] using (Parity.native_tag (0:V))
  · intro j ih
    rw [Internal.negPrefix_succ,Parity.pre_step,Parity.q_exact,FreeGenerator.atCode_eq]
    let x := Internal.negPrefix base j D bot
    let y := Code.neg (Internal.atCode base (j+1) D bot)
    let A := Code.and x y
    change VBase D (Code.imp A (Code.and (Parity.pre base D (j+1)) y))
    apply (vector_base_deduction (sentAnd _ _ (hsent j) (sentNeg _ (Internal.sent_atCode _ _ _ _)))).mp
    have hA : VBase (concat D A) A := vector_base_axiom D A
    have hx : VBase (concat D A) x := vector_base_mp
      (vector_conj_projection (concat D A) x y true) hA
    have hy : VBase (concat D A) y := vector_base_mp
      (vector_conj_projection (concat D A) x y false) hA
    exact vector_base_and (vector_base_mp (vector_base_append_mono _ _ _ ih) hx) hy

/-- The native low certificate at a, plus the same literal ¬P_a as
its last conjunct, supplies the *whole* lower prefix for the hit at a+1. -/
theorem vector_low_through (D a : V) :
    VBase D (Code.imp (Code.neg (Parity.q vectorNamedProvability D a))
      (Parity.pre vectorNamedProvability D (a+1))) := by
  let bot : V := Code.neg (Code.eqn 0 0)
  let b := vectorNamedProvability
  rw [Parity.q_exact,FreeGenerator.atCode_eq]
  apply vector_base_postcompose (sentNeg _ (Internal.sent_atCode b a D bot)) ?_
    (vector_low_prefix_adjust D a)
  apply PA_to_vector
  refine ⟨NativeLow.nativeLowProof b a D bot,?_⟩
  simpa only [Internal.lowProgram,interp_imp,interp_neg,Internal.eval_atProgram,Internal.negPrefix] using
    NativeLow.nativeLowProof_code b a D bot

end PropSnd.NumeralRule.PositiveHistory
