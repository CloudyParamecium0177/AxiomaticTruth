import PropSnd.NumeralRule.WitnessTupleClosing
import PropSnd.NumeralRule.WitnessTupleFoldProjection
import PropSnd.NumeralRule.WitnessTupleSignedLegality
import PropSnd.NumeralRule.WitnessTupleFinish
import PropSnd.NumeralRule.WitnessVectorConsequence
import PropSnd.NumeralRule.WitnessVectorSignChoice

namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.NamedEncode PropSnd.NumeralRule.WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 2900000

open private only_ex_body from PropSnd.NumeralRule.WitnessTupleAssembler

private theorem rowInstance_sent {p : V} (hp : Sent p) (he : (exTagP .arg).eval p = 1)
    (a : V) : Sent (rowInstance p a) := by
  exact sentInstance (sent_all (only_ex_body (exTagP_sound he ▸ hp))) a

/-- The actual signed tuple can be supplied at each standard next-stage
consistency check; this does not itself claim existence of a single
model/table satisfying every standard stage. -/
theorem tupleChoice_actual (n : ℕ) (k bound z out : V)
    (hk : ∀ i < len k, Sent (nth k i))
    (hz : z < Exp.exp (bound+1)) (hcan : ∀ i < bound+1, ¬Sent i → i∉z)
    (hOut : Sent out)
    (hCons : let signed := π₁ (scanSteps k ⟪z,0⟫ (bound+1))
      ¬ Level VBase (n+1) signed out) :
    ∃ v, validP.eval ⟪k,⟪bound,v⟫⟫ = 1 ∧
      ∀ i : ℕ, i ≤ n → ¬ Level VBase i (updateP.eval ⟪k,⟪bound,v⟫⟫) out := by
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
  refine tupleChoice_of_certificates n k bound z out W hz hcan hOut hW hCons hTerminal ?_ ?_
  · change ∀ w, len w ≠ π₂ (π₂ s) → VBase K (imp (replace 0 (num w) W) out)
    intro w hw
    apply (vector_base_deduction (sentInstance hW w)).mp
    have hn : len w ≠ len r := fun e => hw (e.trans hsR)
    have hWproof := vector_base_axiom K (replace 0 (num w) W)
    have hMproof := vector_tupleLink_project ht0 hScope hWproof
    exact (tupleFold_illLength (out:=out) hF le_rfl ht hu hy htu.ne hty.ne huy.ne hR
      _ le_rfl w hn).1 hMproof
  · change ∀ w, len w = π₂ (π₂ s) → Level VBase n (updateP.eval ⟪k,⟪bound,⟪z,w⟫⟫⟫) out → Level VBase n (concat K (replace 0 (num w) W)) out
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
    change Level VBase n J out
    apply vector_consequence_transfer_level n ?_ H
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
      refine ⟨rowInstance_sent hOld.1 hOld.2.1 _,?_⟩
      have hpro := tupleFold_project (k:=J) hF le_rfl ht hu hy htu.ne hty.ne huy.ne hR
        (len r) le_rfl w hLenR v hvR
      have hq := hpro.1 hMproof
      change VBase J (rowInstance (nth r (len r-(len r-v))) (nth w v)) at hq
      rw [hNat] at hq
      exact hq

/-- Apply the already verified Θ realization theorem to the actual
finite-choice certificates. The sole consistency hypothesis here is the
absence of a derivation of out at each *standard* rank from the source. -/
theorem realizeTable_vector {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    (k bound out big : V) (hbig : CountableWitness.Nonstandard big)
    (hk : ∀ i < len k, Sent (nth k i)) (hOut : Sent out)
    (hCons : ∀ n : ℕ, ¬ Level VBase n k out) :
    ∃ v, validP.eval ⟪k,⟪bound,v⟫⟫ = 1 ∧
      ∀ i : ℕ, ¬ Level VBase i (updateP.eval ⟪k,⟪bound,v⟫⟫) out := by
  apply realizeTable cl ind vectorNamedProvability k bound out big hbig
  intro n
  obtain ⟨z,hz,hcan,hSigned⟩ := vectorSignScan (n+1) k (bound+1) 0 out (hCons (n+1)) hOut
  obtain ⟨v,hv,hRank⟩ := tupleChoice_actual n k bound z out hk hz hcan hOut hSigned
  exact ⟨v,hv,fun i hi => hRank i hi.le⟩

end
end PropSnd.NumeralRule.WitnessTable
