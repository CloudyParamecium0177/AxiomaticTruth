import PropSnd.NumeralRule.PositiveHistorySatAgreementStep
import PropSnd.NumeralRule.PositiveHistorySourceAtom

set_option maxHeartbeats 80000
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness PropSnd.Reflection
open scoped LO.FirstOrder.Arithmetic
open Code
open private satAt_depth0 satAt_succ satEnv_lookup0 satEnv_lookup1 from PropSnd.NumeralRule.PositiveHistorySatAgreementStep
open private dx_closed from PropSnd.Reflection.GlobalNamedFixedChart
open private unaryDx from PropSnd.NumeralRule.PositiveHistorySourceAtom
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private noncomputable def satTraceRow (b i : V) : V :=
  if logicalDepth (i % b) ≤ i / b then satAgreementRow (i/b) (i%b) else eqn 0 0

instance : Language.DefinableFunction₂ ℒₒᵣ (satTraceRow (V:=V)) := by
  let P (z b i : V) :=
      (logicalDepth (i%b) ≤ i/b ∧ z = satAgreementRow (i/b) (i%b)) ∨
      (¬ logicalDepth (i%b) ≤ i/b ∧ z = eqn 0 0)
  have defn : Language.DefinableRel₃ ℒₒᵣ P := by unfold P; arith_def
  apply defn.of_iff
  intro v
  change v 0 = satTraceRow (v 1) (v 2) ↔ P (v 0) (v 1) (v 2)
  unfold satTraceRow P
  by_cases h : logicalDepth (v 2 % v 1) ≤ v 2 / v 1 <;> simp [h]

theorem satAt_agreement {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (d f : V) (h : logicalDepth f ≤ d) (e : V) :
    Dx (Dof U) f e ↔ satAt (Dof U) d f (Witness.restr e (fvl f)) := by
  let b := f+1
  have hb : 0 < b := pos_iff_one_le.mpr le_add_self
  let n := (d+1)*b
  have cs := Dof_clauses ((wclauses_num_iff U).mpr cl)
  letI : Language.DefinableFunction₁ ℒₒᵣ (satTraceRow b) := by arith_def
  have trace : ∀ i<n, U (satTraceRow b i) := by
    apply definable_truth_trace θ (satTraceRow b) n
    intro i _ ih
    by_cases hh : logicalDepth (i%b) ≤ i/b
    · change U (ite _ _ _)
      rw [if_pos hh]
      apply (satAgreementRow_read cl θ _ _).mpr
      intro e'
      generalize hk : i/b = k at hh ⊢
      rcases zero_or_succ k with rfl | ⟨j,rfl⟩
      · exact satAt_depth0 cs _ _ hh
      · apply satAt_succ cs _ _ _ hh
        intro g hg hd eg
        have gb : g < b := hg.trans (mod_lt _ hb)
        let r := j*b+g
        have hr : r < i := by
          have hs : r < (j+1)*b := by
            rw [add_mul,one_mul]
            exact add_lt_add_left gb _
          have ht : (j+1)*b ≤ i := by
            have hEq : i = (j+1)*b + i%b := by
              simpa [hk,mul_comm] using (div_add_mod i b).symm
            rw [hEq]
            exact le_self_add
          exact hs.trans_le ht
        have H := ih r hr
        unfold satTraceRow r at H
        rw [div_mul_add _ _ gb,mod_mul_add_of_lt _ _ gb,if_pos hd] at H
        exact (satAgreementRow_read cl θ j g).mp H eg
    · change U (ite _ _ _)
      rw [if_neg hh]
      have hz : ClosedTerm (0:V) := fun x r => Code.sub_zero x r
      exact (cl.atom 0 0 hz hz).mpr rfl
  have hf : f < b := lt_add_one _
  let i := d*b+f
  have hi : i < n := by
    change d*b+f < (d+1)*b
    rw [add_mul,one_mul]
    exact add_lt_add_left hf _
  have H := trace i hi
  unfold satTraceRow i at H
  rw [div_mul_add _ _ hf,mod_mul_add_of_lt _ _ hf,if_pos h] at H
  exact (satAgreementRow_read cl θ d f).mp H e

theorem localSatInstance_agreement {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (d w : V) (hw : Sent w) (hd : logicalDepth w ≤ d) :
    U (localSatInstanceP.eval ⟪d,w⟫) ↔ U w := by
  have cs := Dof_clauses ((wclauses_num_iff U).mpr cl)
  rw [localSatInstance_exact,← unaryDx cl θ 0 _ 0 w (localSatCode_only d)]
  rw [localSatCode_readAt cs]
  have hg : lookupE (concat (0:V) ⟪0,w⟫) 0 = w := by rw [lookupE_concat,if_pos rfl]
  rw [hg]
  have empty : Witness.restr (0:V) (fvl w) = 0 := by
    have l : len (fvl w) = 0 := by
      by_contra hn
      have hf := fvl_free (f:=w) (i:=0) (pos_iff_ne_zero.mpr hn)
      exact (freeIn_iff_zero _ _).mp hf (hw _ 0)
    apply nth_ext
    · simp [len_restr,l]
    · intro j hj
      rw [len_restr,l] at hj
      exact False.elim (not_lt_of_ge (zero_le j) hj)
  have H := satAt_agreement cl θ d w hd 0
  rw [empty, dx_closed (T:=U) hw 0] at H
  exact ⟨fun h => H.mpr h.2, fun h => ⟨hw,H.mp h⟩⟩

/-- Exact source query domain, without adding a typing condition on U. -/
theorem localSatInstance_domain {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (d w : V) :
    U (localSatInstanceP.eval ⟪d,w⟫) ↔ Sent w ∧ logicalDepth w ≤ d ∧ U w := by
  have cs := Dof_clauses ((wclauses_num_iff U).mpr cl)
  have hr : U (localSatInstanceP.eval ⟪d,w⟫) ↔ Sent w ∧ satAt (Dof U) d w 0 := by
    rw [localSatInstance_exact,← unaryDx cl θ 0 _ 0 w (localSatCode_only d)]
    rw [localSatCode_readAt cs]
    have hg : lookupE (concat (0:V) ⟪0,w⟫) 0 = w := by rw [lookupE_concat,if_pos rfl]
    rw [hg]
  constructor
  · intro h
    obtain ⟨hw,hs⟩ := hr.mp h
    have hd : logicalDepth w ≤ d := by
      unfold satAt at hs
      rcases zero_or_succ d with rfl | ⟨j,rfl⟩
      · rw [satBase_read cs] at hs
        simpa only [satEnv_lookup0] using hs.2.1
      · rw [satSucc_read cs] at hs
        simpa only [satEnv_lookup0] using hs.2.1
    exact ⟨hw,hd,(localSatInstance_agreement cl θ d w hw hd).mp h⟩
  · rintro ⟨hw,hd,h⟩
    exact (localSatInstance_agreement cl θ d w hw hd).mpr h

end PropSnd.NumeralRule.PositiveHistory
