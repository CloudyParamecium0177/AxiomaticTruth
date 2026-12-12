import TruthLib.RigidityArithmeticUpperSatProofBoundShift
import TruthLib.RigidityArithmeticUpperSatProofPackedAssignment

/-! The exact raw-vector matrix for unpacking decoded assignments.
We compare raw vectors (the result of decode), not potentially
noncanonical preimages under decode. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 500000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def rawPackedMatrix (k u : M) : M :=
  subst ℒₒᵣ ?[^&u,boundAssignmentCode k] (⌜decGraph.val⌝ : M)

theorem rawPackedMatrix_scoped (k u : M) :
    IsSemiformula ℒₒᵣ k (rawPackedMatrix k u) :=
  (Sentence.quote_isSemiformula (V := M) decGraph.val).subst
    (IsSemitermVec.doubleton.mpr ⟨by simp,(boundAssignmentCode_closed k).isSemiterm⟩)

@[simp] theorem rawPackedMatrix_shift (k u : M) :
    shift ℒₒᵣ (rawPackedMatrix k u) = rawPackedMatrix k (u+1) := by
  unfold rawPackedMatrix
  have ht := (boundAssignmentCode_closed k).isSemiterm
  have hV : IsSemitermVec ℒₒᵣ (2:M) k ?[^&u,boundAssignmentCode k] :=
    IsSemitermVec.doubleton.mpr ⟨by simp,ht⟩
  have hG := Language.IsSemisentence.quote (V := M) decGraph.val
  rw [shift_substs hG.isSemiformula hV,hG.shift_eq]
  simp only [Nat.cast_ofNat]
  rw [termShiftVec_cons₂ (by simp) ht.isUTerm,
    termShift_fvar,(boundAssignmentCode_closed k).termShift_eq]

theorem rawPackedMatrix_shiftBy (k u j : M) :
    shiftBy j (rawPackedMatrix k u) = rawPackedMatrix k (u+j) := by
  induction j using ISigma1.sigma1_succ_induction
  · unfold rawPackedMatrix
    definability
  case zero => simp
  case succ j ih => rw [shiftBy_succ,ih,rawPackedMatrix_shift,add_assoc]

theorem rawPackedMatrix_open (k u : M) :
    subst ℒₒᵣ (fvarVec k) (rawPackedMatrix k u) =
      subst ℒₒᵣ ?[^&u,assignmentCode k] (⌜decGraph.val⌝ : M) := by
  unfold rawPackedMatrix
  have ht := (boundAssignmentCode_closed k).isSemiterm
  have hV : IsSemitermVec ℒₒᵣ (2:M) k ?[^&u,boundAssignmentCode k] :=
    IsSemitermVec.doubleton.mpr ⟨by simp,ht⟩
  have hG := Language.IsSemisentence.quote (V := M) decGraph.val
  rw [substs_substs hG.isSemiformula (isSemitermVec_fvarVec k 0) hV]
  simp only [Nat.cast_ofNat]
  rw [termSubstVec_cons₂ (by simp) ht.isUTerm,
    termSubst_fvar,boundAssignment_fvar_roundtrip]

theorem rawPackedMatrix_shiftBy_head (k u j : M) :
    shiftBy j (^∃ (rawPackedMatrix (k+1) u)) = ^∃ (rawPackedMatrix (k+1) (u+j)) := by
  induction j using ISigma1.sigma1_succ_induction
  · unfold rawPackedMatrix
    definability
  case zero => simp
  case succ j ih =>
    rw [shiftBy_succ,ih,shift_exs (rawPackedMatrix_scoped (k+1) (u+j)).isUFormula,
      rawPackedMatrix_shift,add_assoc]

theorem rawPackedMatrix_open_head (k u : M) :
    subst ℒₒᵣ (fvarVec k) (^∃ (rawPackedMatrix (k+1) u)) =
      ^∃ (subst ℒₒᵣ ?[^&u,pTermCode (^#0) (termBShift ℒₒᵣ (assignmentCode k))]
        (⌜decGraph.val⌝ : M)) := by
  rw [substs_ex (rawPackedMatrix_scoped (k+1) u).isUFormula,rawPackedMatrix,boundAssignmentCode_succ]
  have ht := (boundAssignmentCode_closed k).isSemiterm
  have hs := pTermCode_semis (by simp : IsSemiterm ℒₒᵣ (k+1) (^#0)) ht.termBShift
  have hV : IsSemitermVec ℒₒᵣ (2:M) (k+1) ?[^&u,pTermCode (^#0) (termBShift ℒₒᵣ (boundAssignmentCode k))] :=
    IsSemitermVec.doubleton.mpr ⟨by simp,hs⟩
  have hv := isSemitermVec_fvarVec (L := ℒₒᵣ) k (0:M)
  rw [substs_substs (Sentence.quote_isSemiformula (V:=M) decGraph.val) hv.qVec hV]
  simp only [Nat.cast_ofNat]
  rw [termSubstVec_cons₂ (by simp) hs.isUTerm,termSubst_fvar,pTermCode_termSubst
    (by simp) ht.termBShift.isUTerm hv.qVec,termSubst_bvar,
    show (qVec ℒₒᵣ (fvarVec k)).[0] = ^#0 by simp [qVec],
    substs_qVec_bShift ht hv,boundAssignment_fvar_roundtrip]

end TruthLib.RigidityArithmeticUpper.SatBlock
