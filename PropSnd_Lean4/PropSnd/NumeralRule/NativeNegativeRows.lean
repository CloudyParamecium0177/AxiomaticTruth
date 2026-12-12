import PropSnd.NumeralRule.NativeNegativeCriticalJoinPR
import PropSnd.NumeralRule.PositiveHistoryNegativeStepSucc
import PropSnd.NumeralRule.PositiveHistoryVectorTerminalSeed
import PropSnd.NumeralRule.NativeVectorNegativeSeed

/-! The uniform arithmetic coefficient for STEP. The left row is *really*
a stage-one vector refutation, the right row is a native PA implication
for every numeral instance. Neither premise quantifies over truth. -/
namespace PropSnd.NumeralRule.NativeNegative
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open WitnessVectorBase PositiveHistory NamedEncode NativeJointTerminal NativeNegativeQuery
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 900000

open private body body_instance eval_terminal eval_range from PropSnd.NumeralRule.Interpretation
open private vector_base_neg_and from PropSnd.NumeralRule.PositiveHistoryNegativeCriticalInstance
open private literalQuery_sent from PropSnd.NumeralRule.PositiveHistoryNegativeRankRange
open private vector_conj_projection from PropSnd.NumeralRule.PositiveHistoryInitLow
open private trueSigmaPair from PropSnd.NumeralRule.NativeInRangeCertificate

private abbrev base := vectorNamedProvability

def negAt (i K w : V) : V := Code.neg (Internal.atCode base i K w)
def crit (i K w : V) : V := Code.neg (criticalTest i K w)
def mat (i K w : V) : V := Code.and (negAt i K w) (rejectReabstract (crit i K w))
def negTest (K w m : V) : V := Code.neg (qf 3 ![num K,num w,num m] (Internal.terminal base))
def negQuery (i K m : V) : V := Code.neg (literalQuery m (Internal.template base i K))
def Trm (K w m : V) := Semiformula.Evalbm V ![K,w,m] (Internal.terminal base)

theorem sent_neg (i K w : V) : Sent (negAt i K w) := sentNeg _ (Internal.sent_atCode base i K w)

theorem only_crit (i K w : V) : Only 1 (crit i K w) := by
  intro x r hx
  have hs : replace x r (allQ 1 (crit i K w)) = allQ 1 (crit i K w) :=
    criticalRejection_sent i K w x r
  rw [sub_allQ,if_neg (Ne.symm hx)] at hs
  exact (PropSnd.Hilbert.allQ_inj hs).2

theorem sent_mat (i K w : V) : Sent (allQ 0 (mat i K w)) := by
  apply sent_all
  intro x r hx
  rw [mat,sub_and,sent_neg i K w x r,rejectReabstract_only (only_crit i K w) x r hx]

theorem row_eq (i K w m : V) :
    replace 0 (num m) (mat i K w) =
      Code.and (negAt i K w) (replace 0 (num m) (rejectReabstract (crit i K w))) := by
  rw [mat,sub_and,sent_neg i K w 0 (num m)]

theorem terminal_row (i K w : V) : Trm K (negAt (i+1) K w) (mat i K w) := by
  apply (eval_terminal _ _ _ _).mpr
  refine ⟨sent_neg _ _ _,sent_mat _ _ _,?_⟩
  have h := vector_base_terminal_join (sent_mat i K w)
      (vector_base_vacuous_terminal (sent_neg i K w) K)
      (vector_reabstract_terminal (k:=K) (only_crit i K w))
  apply (vector_base_iff _ _).mpr
  rw [encode_imp,←show encodeFormula (Code.and (negAt i K w) (allQ 1 (crit i K w))) =
      encodeFormula (negAt (i+1) K w) from negativeCriticalJoin_encode i K w,←encode_imp]
  exact (vector_base_iff _ _).mp h

theorem test_sent (K w m : V) : Sent (negTest K w m) :=
  sentNeg _ (sent_qf 3 (fun j => by fin_cases j <;> exact num_closed _) _)

theorem test_rankOne (K w m : V) (h : ¬ Trm K w m) :
    Level VBase 1 K (negTest K w m) := by
  let q := ⟪K,w,m⟫
  let M := terminalRejectMatrix q
  have hs : Sent (allQ 0 M) := sent_all (terminalRejectMatrix_only q)
  have hall := (vectorTerminalReject_all K w m).mpr h
  refine Or.inr ⟨test_sent K w m,M,hs,?_,vector_terminal_reject_ordinary K w m⟩
  intro d
  refine ⟨sentInstance hs d,?_⟩
  obtain ⟨p,hp⟩ := trueSigmaPair vectorTerminalReject.sigma_prop d q (hall d)
  change VBase K (replace 0 (num d) (terminalRejectMatrix q))
  rw [terminalRejectMatrix_instance]
  exact (vector_base_iff _ _).mpr ⟨p,FinitePAProof.native_PA_proof_in_extension hp⟩

theorem query_sent (i K m : V) : Sent (negQuery i K m) :=
  sentNeg _ (literalQuery_sent (Internal.only_template base K i))

theorem bad_query (i K m u : V) (h : ∃ t, u = replace 0 (num t) m) :
    VBase K (Code.imp (negAt i K u) (negQuery i K m)) := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨p,hp⟩ := negative_query_native m (Internal.template base i K) u t ht
  exact (vector_base_iff _ _).mpr ⟨p,FinitePAProof.native_PA_proof_in_extension hp⟩

theorem rejected (i K w m : V) (side : Bool) :
    VBase K (Code.imp (if side then negTest K w m else negQuery i K m)
      (replace 1 (num m) (crit i K w))) := by
  unfold crit criticalTest
  rw [Code.sub_neg,body_instance _ _ _ _ _ (Internal.only_template base K i)]
  have h := vector_base_neg_and K (qf 3 ![num K,num w,num m] (Internal.terminal base))
    (literalQuery m (Internal.template base i K)) side
  cases side <;> exact h

theorem right_to_row (i K w m b : V) (hb : Sent b)
    (H : VBase K (Code.imp b (replace 1 (num m) (crit i K w)))) :
    VBase K (Code.imp (Code.and (negAt i K w) b) (replace 0 (num m) (mat i K w))) := by
  let a := negAt i K w
  let c := Code.and a b
  have hc : Sent c := sentAnd _ _ (sent_neg i K w) hb
  have t := vector_base_postcompose hb H (vector_reabstract_ground (k:=K) (only_crit i K w) m)
  rw [row_eq]
  apply (vector_base_deduction hc).mp
  have hp := vector_base_axiom K c
  have hx : VBase (concat K c) a := vector_base_mp (vector_conj_projection _ a b true) hp
  have hy : VBase (concat K c) b := vector_base_mp (vector_conj_projection _ a b false) hp
  exact vector_base_and hx (vector_base_mp (vector_base_append_mono _ _ _ t) hy)

theorem left_transfer (i K w m : V) :
    VBase K (Code.imp (Code.and (negAt i K w) (negTest K w m)) (replace 0 (num m) (mat i K w))) :=
  right_to_row _ _ _ _ _ (test_sent _ _ _) (rejected i K w m true)

theorem right_transfer (i K w m u : V) (h : ∃ t, u = replace 0 (num t) m) :
    VBase K (Code.imp (Code.and (negAt i K w) (negAt i K u)) (replace 0 (num m) (mat i K w))) :=
  right_to_row _ _ _ _ _ (sent_neg i K u)
    (vector_base_postcompose (sent_neg i K u) (bad_query i K m u h) (rejected i K w m false))

end
end PropSnd.NumeralRule.NativeNegative
