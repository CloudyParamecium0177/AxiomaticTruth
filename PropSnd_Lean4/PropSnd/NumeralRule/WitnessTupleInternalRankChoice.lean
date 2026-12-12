import PropSnd.NumeralRule.WitnessTupleClosing
import PropSnd.NumeralRule.WitnessTupleFoldProjection
import PropSnd.NumeralRule.WitnessTupleSignedLegality
import PropSnd.NumeralRule.WitnessTupleFinish
import PropSnd.NumeralRule.WitnessVectorConsequence
import PropSnd.NumeralRule.WitnessVectorSignChoice
import PropSnd.NumeralRule.PositiveHistoryRankDeduction
import PropSnd.NumeralRule.InternalRankBaseTransport
import PropSnd.NumeralRule.PositiveHistoryRankMonotonicity

namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.NamedEncode PropSnd.NumeralRule.WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 2900000

open private only_ex_body from PropSnd.NumeralRule.WitnessTupleAssembler

private theorem internalRowInstance_sent {p : V} (hp : Sent p) (he : (exTagP .arg).eval p = 1)
    (a : V) : Sent (rowInstance p a) := by
  exact sentInstance (sent_all (only_ex_body (exTagP_sound he ▸ hp))) a

open private all_matrix_only from PropSnd.NumeralRule.WitnessVectorDeduction

private theorem internalTuple_of_certificates {T : V → Prop}
    (cl : Clauses T) (θ : ThetaInduction T) (n k b z out W : V)
    (hz : z < Exp.exp (b+1)) (hcan : ∀ i < b+1, ¬Sent i → i∉z)
    (hOut : Sent out) (hW : Sent (allQ 0 W))
    (hCons : let signed := π₁ (scanSteps k ⟪z,0⟫ (b+1))
      ¬ T (Internal.atCode vectorNamedProvability (n+1) signed out))
    (hTerminal : let signed := π₁ (scanSteps k ⟪z,0⟫ (b+1))
      VBase signed (imp (allQ 0 (imp W out)) out))
    (hIll : let s := scanSteps k ⟪z,0⟫ (b+1)
      ∀ w, len w ≠ π₂ (π₂ s) →
        VBase (π₁ s) (imp (replace 0 (num w) W) out))
    (hTransfer : let s := scanSteps k ⟪z,0⟫ (b+1)
      ∀ w, len w = π₂ (π₂ s) →
        T (Internal.atCode vectorNamedProvability n (updateP.eval ⟪k,⟪b,⟪z,w⟫⟫⟫) out) →
        T (Internal.atCode vectorNamedProvability n (concat (π₁ s) (replace 0 (num w) W)) out)) :
    ∃ v, validP.eval ⟪k,⟪b,v⟫⟫ = 1 ∧
      ∀ i ≤ n, ¬ T (Internal.atCode vectorNamedProvability i (updateP.eval ⟪k,⟪b,v⟫⟫) out) := by
  let s := scanSteps k ⟪z,0⟫ (b+1)
  let K := π₁ s
  let base := vectorNamedProvability
  have hex : ∃ w, len w = π₂ (π₂ s) ∧
      ¬ T (Internal.atCode base n (updateP.eval ⟪k,⟪b,⟪z,w⟫⟫⟫) out) := by
    by_contra H
    apply hCons
    apply (Internal.truth_atCode_succ cl base n K out).mpr
    right
    refine ⟨hOut,imp W out,?_,?_,hTerminal⟩
    · apply sent_all
      intro x r hx
      rw [sub_imp,all_matrix_only hW x r hx,hOut x r]
    · intro w
      rw [sub_imp,hOut]
      by_cases he : len w = π₂ (π₂ s)
      · have Hbad : T (Internal.atCode base n (updateP.eval ⟪k,⟪b,⟪z,w⟫⟫⟫) out) := by
          by_contra hh
          exact H ⟨w,he,hh⟩
        exact PositiveHistory.truth_rank_deduction_forward cl θ n K _ out
          (sentInstance hW w) hOut (hTransfer w he Hbad)
      · have hq : Sent (imp (replace 0 (num w) W) out) :=
          sentImp _ _ (sentInstance hW w) hOut
        have ht : T (Internal.atCode base 0 K (imp (replace 0 (num w) W) out)) := by
          simpa only [Nat.cast_zero] using (Internal.truth_atCode_standard cl base 0 K _).mpr
            ⟨hq,hIll w he⟩
        exact Internal.truth_atCode_mono cl θ base K _ 0 n (zero_le _) ht
  obtain ⟨w,hw,h⟩ := hex
  exact ⟨⟪z,w⟫,signed_tuple_valid hz hcan hw,
    fun i hi hbad => h (Internal.truth_atCode_mono cl θ base _ out i n hi hbad)⟩

/-- Actual witness selection loses one internal index, not one external
standard level. Every arithmetic certificate for the tuple is unchanged. -/
theorem internalTupleChoice_actual {T : V → Prop}
    (cl : Clauses T) (θ : ThetaInduction T) (n k bound z out : V)
    (hk : ∀ i < len k, Sent (nth k i))
    (hz : z < Exp.exp (bound+1)) (hcan : ∀ i < bound+1, ¬Sent i → i∉z)
    (hOut : Sent out)
    (hCons : let signed := π₁ (scanSteps k ⟪z,0⟫ (bound+1))
      ¬ T (Internal.atCode vectorNamedProvability (n+1) signed out)) :
    ∃ v, validP.eval ⟪k,⟪bound,v⟫⟫ = 1 ∧
      ∀ i ≤ n, ¬ T (Internal.atCode vectorNamedProvability i (updateP.eval ⟪k,⟪bound,v⟫⟫) out) := by
  let s := scanSteps k ⟪z,0⟫ (bound+1)
  let r := existentialRoster z (bound+1)
  let K := π₁ s
  obtain ⟨t,u,y,σ,ht,htu,huy,hY,hF,hScope,hE⟩ := signed_tuple_existence_fresh k z bound
  let W := tupleMatrix t (π₁ (nth σ (len r)))
  have hW : Sent (allQ 0 W) := sent_all (tupleMatrix_only hScope)
  have ht0 : t≠0 := ((zero_le (2:V)).trans_lt ht).ne.symm
  have hu : 2<u := ht.trans htu
  have hy : 2<y := hu.trans huy
  have hty : t<y := htu.trans huy
  have hTerminal : VBase K (imp (allQ 0 (imp W out)) out) :=
    vector_exists_terminal hOut (vector_tuple_link ht0 hScope hE)
  have hR (i : V) (hi : i<len r) : Sent (nth r i) ∧
      (exTagP .arg).eval (nth r i)=1 ∧ nth r i<y := by
    obtain ⟨hs,he,hb,_,_⟩ := (roster_exact k z 0 (bound+1)).2.2 i hi
    exact ⟨hs,he,hb.trans_le hY⟩
  have hsR : len r = π₂ (π₂ s) := (roster_exact k z 0 (bound+1)).1
  have hKS (i : V) (hi : i<len K) : Sent (nth K i) :=
    scan_signed_sent k ⟪z,0⟫ hk _ i hi
  refine internalTuple_of_certificates cl θ n k bound z out W hz hcan hOut hW hCons hTerminal ?_ ?_
  · change ∀ w, len w ≠ π₂ (π₂ s) → VBase K (imp (replace 0 (num w) W) out)
    intro w hw
    apply (vector_base_deduction (sentInstance hW w)).mp
    have hn : len w ≠ len r := fun e => hw (e.trans hsR)
    have hWproof := vector_base_axiom K (replace 0 (num w) W)
    have hMproof := vector_tupleLink_project ht0 hScope hWproof
    exact (tupleFold_illLength (out:=out) hF le_rfl ht hu hy htu.ne hty.ne huy.ne hR
      _ le_rfl w hn).1 hMproof
  · change ∀ w, len w = π₂ (π₂ s) → T (Internal.atCode vectorNamedProvability n (updateP.eval ⟪k,⟪bound,⟪z,w⟫⟫⟫) out) → T (Internal.atCode vectorNamedProvability n (concat K (replace 0 (num w) W)) out)
    intro w hw H
    let j := scanSteps k ⟪z,w⟫ (bound+1)
    let P := π₁ (π₂ j)
    let J := concat K (replace 0 (num w) W)
    let U := updateP.eval ⟪k,⟪bound,⟪z,w⟫⟫⟫
    have hLenR : len w = len r := hw.trans hsR.symm
    have hFrozen : π₁ j = K := (scanSteps_signed_frozen k z w 0 (bound+1)).1
    have hUP : U = appendPart K P (len P) := by
      unfold U
      rw [updateP_eval,hFrozen]
    have hPLen : len r = len P := (roster_exact k z w (bound+1)).2.1
    have hWproof : VBase J (replace 0 (num w) W) := vector_base_axiom K _
    have hMproof : VBase J (replace t (num w) (π₁ (nth σ (len r)))) :=
      vector_tupleLink_project ht0 hScope hWproof
    change T (Internal.atCode vectorNamedProvability n J out)
    refine Internal.truth_atCode_transport_base cl θ vectorNamedProvability vectorNamedProvability U J n ?_ out H
    intro p hp
    apply vector_consequence_transfer hp
    intro i hi
    change i < len U at hi
    rw [hUP,len_append] at hi
    by_cases hiK : i < len K
    · change Sent (nth U i) ∧ VBase J (nth U i)
      rw [hUP,appendPart_left _ _ _ _ hiK]
      exact ⟨hKS i hiK, vector_base_append_mono _ _ _ (vector_base_listed hiK rfl)⟩
    · let v := i-len K
      have e : len K+v=i := by
        rw [add_comm]
        exact tsub_add_cancel_of_le (le_of_not_gt hiK)
      have hv : v<len P := (add_lt_add_iff_left (len K)).mp (e.symm ▸ hi)
      have hvR : v<len r := hPLen.symm ▸ hv
      have hOld := (roster_exact k z w (bound+1)).2.2 v hvR
      have hNat : len r-(len r-v)=v := tsub_tsub_cancel_of_le hvR.le
      have hRead : nth U i = rowInstance (nth r v) (nth w v) := by
        rw [←e,hUP,appendPart_right _ _ _ _ hv]
        exact hOld.2.2.2.2
      change Sent (nth U i) ∧ VBase J (nth U i)
      rw [hRead]
      refine ⟨internalRowInstance_sent hOld.1 hOld.2.1 _,?_⟩
      have hpro := tupleFold_project (k:=J) hF le_rfl ht hu hy htu.ne hty.ne huy.ne hR
        (len r) le_rfl w hLenR v hvR
      have hq := hpro.1 hMproof
      change VBase J (rowInstance (nth r (len r-(len r-v))) (nth w v)) at hq
      rw [hNat] at hq
      exact hq

end
end PropSnd.NumeralRule.WitnessTable
