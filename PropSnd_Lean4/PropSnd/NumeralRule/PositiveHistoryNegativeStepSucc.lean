import PropSnd.NumeralRule.PositiveHistoryNegativeCriticalInstance
import PropSnd.NumeralRule.PositiveHistoryNegativeReabstract
import PropSnd.NumeralRule.PositiveHistoryRankAnd

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance negativeStepSuccessorDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne

open private body closedCritical from PropSnd.NumeralRule.Interpretation
open private em_pair from PropSnd.NumeralRule.ParityNative

/-- Actual strict successor of negative lifting modulo one fixed
rank-one lemma for the terminal checker and the predecessor instance.
The higher rule in this proof uses the literal name-zero wrapper. -/
theorem truth_rank_negative_step_succ {T : V → Prop} (cl : Clauses T) (θ : ThetaInduction T)
    (i K w : V) (hw : Sent w)
    (h : ¬T (Internal.atCode vectorNamedProvability (i+1) K w))
    (prior : ∀ u, Sent u → ¬T (Internal.atCode vectorNamedProvability i K u) →
      T (Internal.atCode vectorNamedProvability (i+1) K
        (Code.neg (Internal.atCode vectorNamedProvability i K u))))
    (terminalRankOne : ∀ m,
      let term := qf 3 ![num K,num w,num m] (Internal.terminal vectorNamedProvability)
      ¬T term → T (Internal.atCode vectorNamedProvability 1 K (Code.neg term))) :
    T (Internal.atCode vectorNamedProvability (i+1+1) K
      (Code.neg (Internal.atCode vectorNamedProvability (i+1) K w))) := by
  let b := vectorNamedProvability
  let f := Internal.template b i K
  let Q := body b K w (variableTerm 1) f
  let B := Code.neg Q
  let A := Code.neg (Internal.atCode b i K w)
  let C := allQ 1 B
  let g := rejectReabstract B
  have hAt : Internal.atCode b (i+1) K w =
      Code.or (Internal.atCode b i K w) (exQ 1 Q) := by
    unfold Internal.atCode
    rw [Internal.template_succ,sub_or,closedCritical]
  have hPrev : ¬T (Internal.atCode b i K w) := fun Hp =>
    h ((Internal.truth_atCode_succ cl b i K w).mpr (Or.inl Hp))
  have hCloseQ : Sent (exQ 1 Q) := by
    have honly := Internal.only_critical b K f (Internal.only_template b K i)
    have hs := sentInstance (sent_all honly) w
    exact closedCritical b K w f ▸ hs
  have hC : Sent C := sent_of_sent_neg hCloseQ
  have hB : Only 1 B := by
    intro z r hz
    have hs := hC z r
    rw [sub_allQ,if_neg (Ne.symm hz)] at hs
    exact (PropSnd.Hilbert.allQ_inj hs).2
  have hg : Sent (allQ 0 g) := sent_all (rejectReabstract_only hB)
  have hBs := truth_rank_all_negative_critical cl θ i K w h prior terminalRankOne
  have hQ : T (Internal.atCode b (i+1+1) K C) := by
    apply (Internal.truth_atCode_succ cl b (i+1) K C).mpr
    refine Or.inr ⟨hC,g,hg,?_,vector_reabstract_terminal hB⟩
    intro m
    exact truth_rank_succ_postcompose cl K i _ _
      (sentInstance hC m) (sentInstance hg m) (vector_reabstract_ground hB m) (hBs m)
  have ha : Sent A := sentNeg _ (Internal.sent_atCode b i K w)
  have hp : T (Internal.atCode b (i+1+1) K A) :=
    Internal.truth_atCode_mono cl θ b K A (i+1) (i+1+1) (lt_add_one _).le (prior w hw hPrev)
  have both := truth_rank_and cl θ (i+1+1) K A C ha hC hp hQ
  have eq : encodeFormula (Code.and A C) =
      encodeFormula (Code.neg (Internal.atCode b (i+1) K w)) := by
    rw [hAt]
    rw [show Code.or (Internal.atCode b i K w) (exQ 1 Q) =
      Code.neg (Code.and (Code.neg (Internal.atCode b i K w)) (Code.neg (exQ 1 Q))) from rfl]
    simp [A,C,B,Code.exQ,encodeFormula,encodeComplement,formulaPair_neg,formulaPair_and]
  have hOrd : VBase K (Code.imp (Code.and A C) (Code.neg (Internal.atCode b (i+1) K w))) := by
    apply (vector_base_iff _ _).mpr
    rw [encode_imp,←eq]
    have em := Theory.Derivable.or (em_pair (Code.and A C)).exchange
    obtain ⟨d,hd⟩ := Theory.Derivable.toProvable em
    exact ⟨d,FinitePAProof.native_PA_proof_in_extension hd⟩
  exact truth_rank_succ_postcompose cl K (i+1) _ _ (sentAnd _ _ ha hC)
    (sentNeg _ (Internal.sent_atCode b (i+1) K w)) hOrd both

end PropSnd.NumeralRule.PositiveHistory
