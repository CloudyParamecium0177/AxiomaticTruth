import TruthLib.RigidityArithmeticUpperSatProofFrontierVector

/-! Exact initial vector: opening ambient slots under a wholly pending
mixed prefix leaves every bound slot fixed and ambient names literal. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 450000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem qVecBy_fvarVec_nth (k n j : M) (h : j<k+n) :
    (qVecBy k (fvarVec n)).[j] = (if j<k then ^#j else ^&(j-k)) := by
  classical
  suffices ∀ k j : M, j<k+n → (j<k → (qVecBy k (fvarVec n)).[j] = ^#j) ∧
      (k≤j → (qVecBy k (fvarVec n)).[j] = ^&(j-k)) by
    by_cases hj : j<k
    · rw [ite_eq_left hj]; exact (this k j h).1 hj
    · rw [ite_eq_right hj]; exact (this k j h).2 (le_of_not_gt hj)
  intro k
  induction k using ISigma1.pi1_succ_induction
  · definability
  case zero =>
    intro j hj
    have hj' : j<n := by simpa using hj
    simp [nth_fvarVec n j hj']
  case succ k ih =>
    intro j hj
    have hV := (qVecBy_typed (isSemitermVec_fvarVec (L:=ℒₒᵣ) n 0) k).isUTerm
    rcases zero_or_succ j with rfl | ⟨j,rfl⟩
    · simp [Bootstrapping.qVec]
    · have hj' : j<k+n := by simpa [add_right_comm] using hj
      have hjv : j<n+k := by simpa [add_comm] using hj'
      have hlen := hV.lh
      rw [qVecBy_succ,Bootstrapping.qVec,nth_adjoin_succ,←hlen,
        nth_termBShiftVec hV hjv]
      constructor
      · intro hk
        have hk' : j<k := by simpa using hk
        rw [(ih j hj').1 hk',termBShift_bvar]
      · intro hk
        have hk' : k≤j := by simpa using hk
        rw [(ih j hj').2 hk',termBShift_fvar,add_tsub_add_eq_tsub_right]

theorem frontierVec_origin (pos : M → M → M) (o off old n : M) :
    FrontierVec pos o off old 0 0 n (qVecBy old (fvarVec n)) := by
  refine ⟨?_,?_⟩
  · have h := (qVecBy_typed (isSemitermVec_fvarVec (L:=ℒₒᵣ) n 0) old).isUTerm.lh
    simpa [add_comm] using h.symm
  · intro j hj
    rw [qVecBy_fvarVec_nth old n j hj]
    by_cases h : j<old
    · rw [ite_eq_left h,frontierSlot_pending pos (by simpa using h)]
    · rw [ite_eq_right h,frontierSlot_ambient pos (le_of_not_gt h),zero_add]

end TruthLib.RigidityArithmeticUpper.SatBlock
