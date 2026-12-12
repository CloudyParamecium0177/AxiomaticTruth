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

/-- Ordinary consequence at arbitrary internal successor rank. Keep the
same actual numeral premises, postcompose the actual terminal proof. -/
theorem truth_rank_succ_postcompose {T : V → Prop} (cl : Clauses T)
    (k n p q : V) (hp : Sent p) (hq : Sent q) (hc : VBase k (Code.imp p q)) :
    T (Internal.atCode vectorNamedProvability (n+1) k p) →
      T (Internal.atCode vectorNamedProvability (n+1) k q) := by
  intro H
  obtain ⟨m,hm,hn,ht⟩ :=
    (Internal.truth_atCode_last cl vectorNamedProvability n k p hp (vector_base_vacuous_terminal hp k)).mp H
  exact (Internal.truth_atCode_succ cl vectorNamedProvability n k q).mpr
    (Or.inr ⟨hq,m,hm,hn,vector_base_postcompose hm ht hc⟩)

noncomputable local instance initConsequencesDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PAInductionRecognizer.paDeltaOne

private theorem PA_to_vector {k p : V} (h : (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula p)) :
    VBase k p := by
  obtain ⟨d,hd⟩ := h
  exact (vector_base_iff k p).mpr ⟨d,FinitePAProof.native_PA_proof_in_extension hd⟩

/-- Ordinary guard for the actual even tagged sentence. The branch q_r
is literally the last premise of B, so the only additional antecedent
needed for σ₀ is the shared lower prefix. -/
theorem vector_even_guard (D r p : V) (hr : r%2=0) (hcap : r≤p) :
    VBase (concat D (Parity.q vectorNamedProvability D r))
      (Code.imp (Parity.pre vectorNamedProvability D r)
        (Parity.sigma vectorNamedProvability D 0 p)) := by
  let q := Parity.q vectorNamedProvability D r
  let C := Parity.pre vectorNamedProvability D r
  let B := concat D q
  let s := Parity.sigma vectorNamedProvability D 0 p
  have hP : VBase (concat B C) (Code.imp (Code.and q C) s) := by
    apply PA_to_vector
    rw [← Parity.hit_exact vectorNamedProvability D r]
    exact Parity.native_hit_to_sigma vectorNamedProvability D 0 r p hr hcap
  have hC : Sent C := Parity.sent_pre vectorNamedProvability D r
  apply (vector_base_deduction hC).mp
  exact vector_base_mp hP (vector_base_and
    (vector_base_append_mono _ _ _ (vector_base_axiom D q)) (vector_base_axiom B C))

end PropSnd.NumeralRule.PositiveHistory
