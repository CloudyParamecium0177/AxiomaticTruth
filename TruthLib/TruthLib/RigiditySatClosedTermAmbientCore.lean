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

def ClosedTerms (e : M) : Prop := IsSemitermVec ℒₒᵣ (len e) 0 e
lemma closed_weaken {t : M} (ht : IsSemiterm ℒₒᵣ 0 t) (k : M) :
    IsSemiterm ℒₒᵣ k t := by
  simpa only [termSubst_zero ht] using (IsSemitermVec.nil (L := ℒₒᵣ) k).termSubst ht
lemma closed_termValue {t : M} (ht : IsSemiterm ℒₒᵣ 0 t) (u : M) :
    termVal u t = termVal 0 t := by
  have res := termVal_termSubst (e := u) (IsSemitermVec.nil (L := ℒₒᵣ) (0 : M)) ht
  have hz : termValVec u 0 (0 : M) = 0 := by
    apply nth_ext' 0 (by simp [len_termValVec (IsSemitermVec.nil (L := ℒₒᵣ) (0 : M)).isUTerm]) (by simp)
    intro i hi
    exact (not_lt_zero hi).elim
  simpa only [termSubst_zero ht,hz] using res

noncomputable def retainClosedVec (k e : M) : M :=
  append (bvarVec 0 k) e

theorem retainClosedVec_wf (k e : M) (hw : ClosedTerms e) :
    IsSemitermVec ℒₒᵣ (k+len e) k (retainClosedVec k e) := by
  refine IsSemitermVec.iff.mpr ⟨by simp [retainClosedVec,append_len],?_⟩
  intro i hi
  by_cases h : i < k
  · rw [retainClosedVec,append_nth_new _ _ _ (by simpa using h),nth_bvarVec 0 k i h]
    simpa [IsSemiterm.bvar] using h
  · have hk : k ≤ i := le_of_not_gt h
    have he : i-k < len e := by
      have hh : k+(i-k)=i := add_tsub_cancel_of_le hk
      exact (add_lt_add_iff_left k).mp (hh.symm ▸ hi)
    have hi' : i = len (bvarVec 0 k) + (i-k) := by
      rw [len_bvarVec,add_tsub_cancel_of_le hk]
    nth_rw 1 [hi']
    rw [retainClosedVec,append_nth_old]
    exact closed_weaken (hw.nth he) _

theorem retainClosedVec_values {u k : M} (hu : len u = k) (e : M) (hec : ClosedTerms e) :
    termValVec u (k+len e) (retainClosedVec k e) = append u (termValVec 0 (len e) e) := by
  have hw := (retainClosedVec_wf k e hec).isUTerm
  apply nth_ext' (k+len e) (by simp [hw]) (by simp [append_len,hu,len_termValVec hec.isUTerm])
  intro i hi
  rw [nth_termValVec hw hi]
  by_cases h : i < k
  · rw [retainClosedVec,append_nth_new _ _ _ (by simpa using h),nth_bvarVec 0 k i h]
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
    rw [retainClosedVec,append_nth_old,append_nth_old,nth_termValVec hec.isUTerm he,closed_termValue (hec.nth he)]

noncomputable def closeMatrixTerms (k e p : M) : M :=
  subst ℒₒᵣ (retainClosedVec k e) p

theorem closeMatrixTerms_bounded {k e p : M}
    (hec : ClosedTerms e) (hp : IsSemiformula ℒₒᵣ (k+len e) p) (hb : IsBounded p) :
    IsSemiformula ℒₒᵣ k (closeMatrixTerms k e p) ∧
      IsBounded (closeMatrixTerms k e p) :=
  ⟨hp.subst (retainClosedVec_wf k e hec),IsBounded.subst (retainClosedVec_wf k e hec) hp hb⟩

theorem closeMatrixTerms_eval {k e p : M} (hec : ClosedTerms e) (hp : IsSemiformula ℒₒᵣ (k+len e) p)
    (hb : IsBounded p) {u : M} (hu : len u = k) :
    BoundedSatisfied u (closeMatrixTerms k e p) ↔ BoundedSatisfied (append u (termValVec 0 (len e) e)) p := by
  unfold closeMatrixTerms
  rw [BoundedSatisfied.subst (retainClosedVec_wf k e hec) hp hb,retainClosedVec_values hu e hec]

theorem retainClosedVec_lift (k e : M) (hec : ClosedTerms e) :
    qVec ℒₒᵣ (retainClosedVec k e) = retainClosedVec (k+1) e := by
  have ho := (retainClosedVec_wf k e hec).isUTerm
  have hn := (retainClosedVec_wf (k+1) e hec).isUTerm
  apply nth_ext' ((k+1)+len e) (by rw [len_qVec ho,add_right_comm]) hn.1.symm
  intro i hi
  rcases zero_or_succ i with rfl | ⟨j,rfl⟩
  · rw [nth_qVec_zero,retainClosedVec,append_nth_new _ _ _ (by simp),nth_bvarVec _ _ _ (by simp)]
    simp
  · have hj : j<k+len e := by
      apply (add_lt_add_iff_right 1).mp
      simpa only [add_right_comm k (len e) 1] using hi
    rw [nth_qVec_succ ho hj]
    by_cases hk : j<k
    · have hk' : j+1 < k+1 := by simpa [add_comm] using add_lt_add_right hk 1
      rw [retainClosedVec,append_nth_new _ _ _ (by simpa using hk),nth_bvarVec _ _ _ hk,
        retainClosedVec,append_nth_new _ _ _ (by simpa using hk'),nth_bvarVec _ _ _ hk']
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
      rw [retainClosedVec,retainClosedVec,append_nth_old,append_nth_old,termBShift_zero (hec.nth he)]

theorem closeMatrixTerms_all {k e p : M} (hec : ClosedTerms e) (hp : IsUFormula ℒₒᵣ p) :
    closeMatrixTerms k e (qqAll p) = qqAll (closeMatrixTerms (k+1) e p) := by
  unfold closeMatrixTerms
  rw [substs_all hp,retainClosedVec_lift _ _ hec]

theorem closeMatrixTerms_exs {k e p : M} (hec : ClosedTerms e) (hp : IsUFormula ℒₒᵣ p) :
    closeMatrixTerms k e (qqExs p) = qqExs (closeMatrixTerms (k+1) e p) := by
  unfold closeMatrixTerms
  rw [substs_ex hp,retainClosedVec_lift _ _ hec]

theorem closeMatrixTerms_bounded_iff {k e p : M}
    (hec : ClosedTerms e) (hp : IsSemiformula ℒₒᵣ (k+len e) p) :
    IsBounded (closeMatrixTerms k e p) ↔ IsBounded p :=
  ⟨IsBounded.of_subst (retainClosedVec_wf k e hec) hp,
    IsBounded.subst (retainClosedVec_wf k e hec) hp⟩

#print axioms closeMatrixTerms_bounded_iff
#print axioms retainClosedVec_lift
#print axioms closeMatrixTerms_all
#print axioms closeMatrixTerms_exs
#print axioms retainClosedVec_wf
#print axioms retainClosedVec_values
#print axioms closeMatrixTerms_eval
end TruthLib.RigidityArithmeticUpper.SatBlock
