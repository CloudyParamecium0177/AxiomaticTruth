import TruthLib.RigidityArithmeticUpperSatBlock
import TruthLib.RigiditySatBoundedAssignmentCloseCore
import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Functions

/-! Preserve the complete quantified prefix and close just the ambient
assignment of the native bounded matrix. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic PAAxiomPrefixes
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def retainPrefixVec (k e : M) : M :=
  append (bvarVec 0 k) (numeralVector e)

theorem retainPrefixVec_wf (k e : M) :
    IsSemitermVec ℒₒᵣ (k+len e) k (retainPrefixVec k e) := by
  refine IsSemitermVec.iff.mpr ⟨by simp [retainPrefixVec,append_len],?_⟩
  intro i hi
  by_cases h : i < k
  · rw [retainPrefixVec,append_nth_new _ _ _ (by simpa using h),nth_bvarVec 0 k i h]
    simpa [IsSemiterm.bvar] using h
  · have hk : k ≤ i := le_of_not_gt h
    have he : i-k < len e := by
      have hh : k+(i-k)=i := add_tsub_cancel_of_le hk
      exact (add_lt_add_iff_left k).mp (hh.symm ▸ hi)
    have hi' : i = len (bvarVec 0 k) + (i-k) := by
      rw [len_bvarVec,add_tsub_cancel_of_le hk]
    nth_rw 1 [hi']
    rw [retainPrefixVec,append_nth_old,numeralVector_nth he]
    exact numeral_semiterm _ _

theorem retainPrefixVec_values {u k : M} (hu : len u = k) (e : M) :
    termValVec u (k+len e) (retainPrefixVec k e) = append u e := by
  have hw := (retainPrefixVec_wf k e).isUTerm
  apply nth_ext' (k+len e) (by simp [hw]) (by simp [append_len,hu])
  intro i hi
  rw [nth_termValVec hw hi]
  by_cases h : i < k
  · rw [retainPrefixVec,append_nth_new _ _ _ (by simpa using h),nth_bvarVec 0 k i h]
    rw [append_nth_new _ _ _ (by simpa [hu] using h)]
    simp
  · have hk : k ≤ i := le_of_not_gt h
    have he : i-k < len e := by
      have hh : k+(i-k)=i := add_tsub_cancel_of_le hk
      exact (add_lt_add_iff_left k).mp (hh.symm ▸ hi)
    have hi₁ : i = len (bvarVec 0 k) + (i-k) := by
      rw [len_bvarVec,add_tsub_cancel_of_le hk]
    have hi₂ : i = len u + (i-k) := by rw [hu,add_tsub_cancel_of_le hk]
    conv_lhs => arg 2; rw [hi₁]
    conv_rhs => rw [hi₂]
    rw [retainPrefixVec,append_nth_old,append_nth_old,numeralVector_nth he,termVal_numeral]

noncomputable def closeMatrixAmbient (k e p : M) : M :=
  subst ℒₒᵣ (retainPrefixVec k e) p

theorem closeMatrixAmbient_bounded {k e p : M}
    (hp : IsSemiformula ℒₒᵣ (k+len e) p) (hb : IsBounded p) :
    IsSemiformula ℒₒᵣ k (closeMatrixAmbient k e p) ∧
      IsBounded (closeMatrixAmbient k e p) :=
  ⟨hp.subst (retainPrefixVec_wf k e),IsBounded.subst (retainPrefixVec_wf k e) hp hb⟩

theorem closeMatrixAmbient_eval {k e p : M} (hp : IsSemiformula ℒₒᵣ (k+len e) p)
    (hb : IsBounded p) {u : M} (hu : len u = k) :
    BoundedSatisfied u (closeMatrixAmbient k e p) ↔ BoundedSatisfied (append u e) p := by
  unfold closeMatrixAmbient
  rw [BoundedSatisfied.subst (retainPrefixVec_wf k e) hp hb,retainPrefixVec_values hu]

theorem retainPrefixVec_lift (k e : M) :
    qVec ℒₒᵣ (retainPrefixVec k e) = retainPrefixVec (k+1) e := by
  have ho := (retainPrefixVec_wf k e).isUTerm
  have hn := (retainPrefixVec_wf (k+1) e).isUTerm
  apply nth_ext' ((k+1)+len e) (by rw [len_qVec ho,add_right_comm]) hn.1.symm
  intro i hi
  rcases zero_or_succ i with rfl | ⟨j,rfl⟩
  · rw [nth_qVec_zero,retainPrefixVec,append_nth_new _ _ _ (by simp),nth_bvarVec _ _ _ (by simp)]
    simp
  · have hj : j<k+len e := by
      apply (add_lt_add_iff_right 1).mp
      simpa only [add_right_comm k (len e) 1] using hi
    rw [nth_qVec_succ ho hj]
    by_cases hk : j<k
    · have hk' : j+1 < k+1 := by simpa [add_comm] using add_lt_add_right hk 1
      rw [retainPrefixVec,append_nth_new _ _ _ (by simpa using hk),nth_bvarVec _ _ _ hk,
        retainPrefixVec,append_nth_new _ _ _ (by simpa using hk'),nth_bvarVec _ _ _ hk']
      simp
    · have hle : k ≤ j := le_of_not_gt hk
      have he : j-k < len e := by
        have hh : k+(j-k)=j := add_tsub_cancel_of_le hle
        exact (add_lt_add_iff_left k).mp (hh.symm ▸ hj)
      have hl : j = len (bvarVec 0 k) + (j-k) := by
        rw [len_bvarVec,add_tsub_cancel_of_le hle]
      have hr : j+1 = len (bvarVec 0 (k+1)) + (j-k) := by
        rw [len_bvarVec,add_right_comm k 1,add_tsub_cancel_of_le hle]
      conv_lhs => arg 2; rw [hl]
      conv_rhs => rw [hr]
      rw [retainPrefixVec,retainPrefixVec,append_nth_old,append_nth_old,numeralVector_nth he,numeral_bShift]

theorem closeMatrixAmbient_all {k e p : M} (hp : IsUFormula ℒₒᵣ p) :
    closeMatrixAmbient k e (qqAll p) = qqAll (closeMatrixAmbient (k+1) e p) := by
  unfold closeMatrixAmbient
  rw [substs_all hp,retainPrefixVec_lift]

theorem closeMatrixAmbient_exs {k e p : M} (hp : IsUFormula ℒₒᵣ p) :
    closeMatrixAmbient k e (qqExs p) = qqExs (closeMatrixAmbient (k+1) e p) := by
  unfold closeMatrixAmbient
  rw [substs_ex hp,retainPrefixVec_lift]

theorem closeMatrixAmbient_bounded_iff {k e p : M}
    (hp : IsSemiformula ℒₒᵣ (k+len e) p) :
    IsBounded (closeMatrixAmbient k e p) ↔ IsBounded p :=
  ⟨IsBounded.of_subst (retainPrefixVec_wf k e) hp,
    IsBounded.subst (retainPrefixVec_wf k e) hp⟩

#print axioms closeMatrixAmbient_bounded_iff
#print axioms retainPrefixVec_lift
#print axioms closeMatrixAmbient_all
#print axioms closeMatrixAmbient_exs
#print axioms retainPrefixVec_wf
#print axioms retainPrefixVec_values
#print axioms closeMatrixAmbient_eval
end TruthLib.RigidityArithmeticUpper.SatBlock
