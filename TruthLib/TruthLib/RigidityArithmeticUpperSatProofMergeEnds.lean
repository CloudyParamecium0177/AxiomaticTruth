import TruthLib.RigidityArithmeticUpperSatProofMergeFrontierFormula
import TruthLib.RigidityArithmeticUpperSatProofFrontierOriginVec
import TruthLib.RigidityArithmeticUpperSatScheduleTail

/-! Initial and terminal matrix identities of the exact native merger
frontier. At the final frontier the actual scheduler embeddings,
not merely their interpreted values, identify the matrices. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 680000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def frontierGlobalPosition (_ : M) (j : M) : M := j

instance frontierGlobalPosition_definable :
    𝚺ᴬ₁-Function₂ (frontierGlobalPosition : M → M → M) := by
  unfold frontierGlobalPosition
  definability

theorem frontierVec_unique {pos : M→M→M} {o off old used i n x y : M}
    (hx : FrontierVec pos o off old used i n x) (hy : FrontierVec pos o off old used i n y) :
    x=y :=
  nth_ext' (old+n) hx.1 hy.1 (fun j hj => (hx.2 j hj).trans (hy.2 j hj).symm)

theorem suffix_expose_head {v k : M} (hk : k < len v) :
    suffix v k = v.[k] ∷ suffix v (k+1) := by
  have hs : len v-(k+1)+1 = len v-k := by
    simpa using (Arithmetic.sub_succ_add_succ hk (0:M))
  apply nth_ext' (len v-k) (suffix_len v k) (by rw [len_adjoin,suffix_len,hs])
  intro j hj
  rcases zero_or_succ j with rfl | ⟨j,rfl⟩
  · rw [suffix_nth_shift hk.le,add_zero,nth_adjoin_zero]
  · rw [suffix_nth_shift hk.le,nth_adjoin_succ,suffix_nth_shift (lt_iff_succ_le.mp hk)]
    congr 1; ac_rfl

theorem suffix_all_used (v : M) : suffix v (len v)=0 := by
  apply len_zero_iff_eq_nil.mp
  rw [suffix_len,tsub_self]

private theorem shiftBy_subst_fixedVec {l m w p : M}
    (hp : IsSemiformula ℒₒᵣ l p) (hw : IsSemitermVec ℒₒᵣ l m w)
    (hs : termShiftVec ℒₒᵣ l w=w) (k : M) :
    shiftBy k (subst ℒₒᵣ w p) = subst ℒₒᵣ w (shiftBy k p) := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih =>
    rw [shiftBy_succ,ih,shift_substs (shiftBy_semiformula hp k) hw,hs,shiftBy_succ]

private theorem embeddingVector_shift_fixed {o off old n : M}
    (hc : ∀ j<old, ∃ r<len o, slot o.[r] = off+j) :
    termShiftVec ℒₒᵣ (old+n) (embeddingVector o off old (old+n)) =
      embeddingVector o off old (old+n) := by
  have hV := (embeddingVector_wellFormed (n:=n) hc).isUTerm
  apply nth_ext' (old+n) (len_termShiftVec hV) (by simp)
  intro j hj
  rw [nth_termShiftVec hV hj,embeddingVector_nth _ _ _ _ _ hj,termShift_bvar]

theorem frontierVec_terminal_global (o n : M) :
    FrontierVec frontierGlobalPosition o 0 (len o) (len o) (len o) n
      (fvarVec (len o+n)) := by
  refine ⟨by simp,?_⟩
  intro j hj
  rw [nth_fvarVec _ _ hj]
  by_cases h : j < len o
  · rw [frontierSlot_consumed frontierGlobalPosition (by simp) h,
      zero_add,frontierGlobalPosition]
    apply congrArg qqFvar
    have he : len o-(j+1)+1 = len o-j := by
      simpa using (Arithmetic.sub_succ_add_succ h (0:M))
    rw [he]
    symm
    apply Arithmetic.sub_remove_left
    exact ((add_comm _ _).trans (tsub_add_cancel_of_le h.le)).symm
  · have hj' := le_of_not_gt h
    rw [frontierSlot_ambient frontierGlobalPosition hj',add_comm,tsub_add_cancel_of_le hj']

theorem frontierVec_terminal_compose {o off old n : M}
    (hc : ∀ j<old, ∃ r<len o, slot o.[r] = off+j) :
    FrontierVec position o off old old (len o) n
      (termSubstVec ℒₒᵣ (old+n) (fvarVec (len o+n)) (embeddingVector o off old (old+n))) := by
  have hV := embeddingVector_wellFormed (n:=n) hc
  refine ⟨len_termSubstVec hV.isUTerm,?_⟩
  intro j hj
  have hterm := hV.nth hj
  rw [embeddingVector_nth _ _ _ _ _ hj] at hterm
  have hidx := IsSemiterm.bvar.mp hterm
  rw [nth_termSubstVec hV.isUTerm hj,embeddingVector_nth _ _ _ _ _ hj,
    termSubst_bvar,nth_fvarVec _ _ hidx]
  by_cases h : j<old
  · rw [frontierSlot_consumed position (by simp) h,image,ite_eq_left h]
  · rw [frontierSlot_ambient position (le_of_not_gt h),image,ite_eq_right h]

theorem frontierMatrix_terminal_transport {o off old n u x p : M}
    (hu : FrontierVec frontierGlobalPosition o 0 (len o) (len o) (len o) n u)
    (hx : FrontierVec position o off old old (len o) n x)
    (hc : ∀ j<old, ∃ r<len o, slot o.[r] = off+j)
    (hp : IsSemiformula ℒₒᵣ (old+n) p) :
    frontierMatrix u (len o) (subst ℒₒᵣ (embeddingVector o off old (old+n)) p) =
      frontierMatrix x (len o) p := by
  have hu' := frontierVec_unique hu (frontierVec_terminal_global o n)
  have hx' := frontierVec_unique (frontierVec_terminal_compose hc) hx
  have he := embeddingVector_wellFormed (n:=n) hc
  unfold frontierMatrix
  rw [hu',shiftBy_subst_fixedVec hp he (embeddingVector_shift_fixed hc),
    substs_substs (shiftBy_semiformula hp _) (isSemitermVec_fvarVec _ 0) he,hx']

theorem frontier_formula_initial {pos : M→M→M} {o off n x p v : M}
    (hx : FrontierVec pos o off (len v) 0 0 n x)
    (hp : IsSemiformula ℒₒᵣ (len v+n) p) :
    wrap v (frontierMatrix x 0 p) = subst ℒₒᵣ (fvarVec n) (wrap v p) := by
  rw [frontierVec_unique hx (frontierVec_origin pos o off (len v) n),frontierMatrix,shiftBy_zero]
  exact (subst_wrap_mixed v (isSemitermVec_fvarVec n 0) (by simpa [add_comm] using hp)).symm

end TruthLib.RigidityArithmeticUpper.SatBlock
