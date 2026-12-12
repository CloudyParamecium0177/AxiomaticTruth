import PropSnd.NumeralRule.PositiveHistoryPositiveInherited
import PropSnd.NumeralRule.PositiveHistoryPositiveTerminal
import PropSnd.NumeralRule.PositiveHistoryPositiveChecker
import PropSnd.NumeralRule.PositiveHistoryPositiveGround
import PropSnd.NumeralRule.PositiveHistoryPositiveIntroduction
import PropSnd.NumeralRule.PositiveHistoryNegativeReabstract
import PropSnd.NumeralRule.PositiveHistoryInternalRankSignScan

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.Hilbert
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance positiveSuccessorDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne

private theorem pa_to_vector {K p : V} (h : (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula p)) :
    VBase K p := by
  obtain ⟨d,hd⟩ := h
  exact (vector_base_iff K p).mpr ⟨d,FinitePAProof.native_PA_proof_in_extension hd⟩

open private query body from PropSnd.NumeralRule.Interpretation in
private theorem vector_positive_fresh_terminal (i K w m : V)
    (h : Semiformula.Evalbm V ![K,w,m] (Internal.terminal vectorNamedProvability)) :
    VBase K (imp (allQ 0 (rejectReabstract
      (positiveInstanceMatrix m (Internal.template vectorNamedProvability i K))))
      (Internal.atCode vectorNamedProvability (i+1) K w)) := by
  let b := vectorNamedProvability
  let P := Internal.template b i K
  let B := positiveInstanceMatrix m P
  let C := allQ 0 (rejectReabstract B)
  let D := allQ 1 B
  let Q := query (num m) P
  have hP : Only 0 P := Internal.only_template b K i
  have hB : Only 1 B := positiveInstanceMatrix_only hP m
  have hC : Sent C := sent_all (rejectReabstract_only hB)
  have hD : VBase K (imp C D) := vector_reabstract_terminal hB
  have hQ : VBase K (imp D Q) := pa_to_vector (positiveTerminal_range_native m P hP)
  have hT := pa_to_vector (K:=K) (vector_terminal_positive_native K w m h)
  have hQ' : VBase (concat K C) Q := (vector_base_deduction hC).mpr (vector_base_postcompose hC hD hQ)
  have hB' : VBase (concat K C) (body b K w (num m) P) :=
    vector_base_and (vector_base_append_mono _ _ _ hT) hQ'
  apply (vector_base_deduction hC).mp
  exact vector_base_mp (vector_base_append_mono _ _ _ (vector_positive_fresh_intro i K w m)) hB'

open private eval_terminal from PropSnd.NumeralRule.Interpretation in
theorem truth_rank_positive_succ {T : V → Prop} (cl : Clauses T) (θ : ThetaInduction T)
    (i K w : V) (hw0 : Sent w) (h : T (Internal.atCode vectorNamedProvability (i+1) K w))
    (prior : ∀ u, Sent u → T (Internal.atCode vectorNamedProvability i K u) →
      T (Internal.atCode vectorNamedProvability i K
        (Internal.atCode vectorNamedProvability i K u))) :
    T (Internal.atCode vectorNamedProvability (i+1) K
      (Internal.atCode vectorNamedProvability (i+1) K w)) := by
  let b := vectorNamedProvability
  let P := Internal.template b i K
  rcases (Internal.truth_atCode_succ cl b i K w).mp h with hi | ⟨hw,m,hm,hU,hOrd⟩
  · exact truth_rank_positive_inherited cl θ i K w (prior w hw0 hi)
  let B := positiveInstanceMatrix m P
  let g := rejectReabstract B
  let output := Internal.atCode b (i+1) K w
  have hP : Only 0 P := Internal.only_template b K i
  have hB : Only 1 B := positiveInstanceMatrix_only hP m
  have hg : Sent (allQ 0 g) := sent_all (rejectReabstract_only hB)
  have hC : Sent (allQ 1 B) := sent_all hB
  apply (Internal.truth_atCode_succ cl b i K output).mpr
  refine Or.inr ⟨Internal.sent_atCode b (i+1) K w,g,hg,?_,?_⟩
  · intro x
    let u := replace 0 (num x) m
    have hu : Sent u := sentInstance hm x
    have hLit : Sent (replace 0 (num u) P) := Internal.sent_atCode b i K u
    have hGround : VBase K (imp (replace 0 (num u) P) (replace 1 (num x) B)) :=
      pa_to_vector (positiveGround_native m x P hP)
    exact truth_rank_postcompose cl K i _ _ (sentInstance hC x) (sentInstance hg x)
      (vector_reabstract_ground hB x)
      (truth_rank_postcompose cl K i _ _ hLit (sentInstance hC x) hGround (prior u hu (hU x)))
  · exact vector_positive_fresh_terminal i K w m ((eval_terminal b K w m).mpr ⟨hw,hm,hOrd⟩)

end
end PropSnd.NumeralRule.PositiveHistory
