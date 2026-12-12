import TruthLib.RigidityArithmeticUpperPrefixMergedMatrix
import TruthLib.RigidityArithmeticUpperSatProofMixedVec

/-! Native bound-vector lifting across the existing internally long
mixed prefix and exact Boolean-merger matrix codes. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 350000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem subst_wrap_mixed (v : M) {n m w p : M}
    (hw : IsSemitermVec ℒₒᵣ n m w) (hp : IsSemiformula ℒₒᵣ (n+len v) p) :
    subst ℒₒᵣ w (wrap v p) = wrap v (subst ℒₒᵣ (qVecBy (len v) w) p) := by
  suffices ∀ v n m w p : M, IsSemitermVec ℒₒᵣ n m w → IsSemiformula ℒₒᵣ (n+len v) p →
      subst ℒₒᵣ w (wrap v p) = wrap v (subst ℒₒᵣ (qVecBy (len v) w) p) from
    this v n m w p hw hp
  apply adjoin_ISigma1.pi1_succ_induction
  · definability
  · simp
  intro b v ih n m w p hw hp
  have hs : n + len (b ∷ v) = (n+1) + len v := by simp; ac_rfl
  rw [hs] at hp
  have ht := (wrap_semiformula v p (n+1)).mpr hp
  have he := ih (n+1) (m+1) (qVec ℒₒᵣ w) p hw.qVec hp
  rw [qVecBy_qVec] at he
  by_cases hb : b=0
  · simp only [wrap_adjoin,hb,ite_true,len_adjoin,substs_ex ht.isUFormula,he]
  · simp only [wrap_adjoin,hb,ite_false,len_adjoin,substs_all ht.isUFormula,he]

theorem open_mergedAnd_code {v w n p q : M}
    (hp : IsSemiformula ℒₒᵣ (len v+n) p) (hq : IsSemiformula ℒₒᵣ (len w+n) q) :
    let o := tags (schedule v w)
    let L := qVecBy (len o) (fvarVec n)
    subst ℒₒᵣ (fvarVec n) (mergedAnd v w n p q) =
      wrap o (subst ℒₒᵣ L (leftBody v w n p) ^⋏ subst ℒₒᵣ L (rightBody v w n q)) := by
  let o := tags (schedule v w)
  have hl : IsSemiformula ℒₒᵣ (len v+len w+n) (leftBody v w n p) := hp.subst (leftMatrix_slots v w n)
  have hr : IsSemiformula ℒₒᵣ (len v+len w+n) (rightBody v w n q) := hq.subst (rightMatrix_slots v w n)
  have hn : n+len o = len v+len w+n := by
    dsimp [o]
    rw [tags_len,schedule_len,add_comm]
  change subst ℒₒᵣ (fvarVec n) (wrap o (leftBody v w n p ^⋏ rightBody v w n q)) = _
  rw [subst_wrap_mixed o (isSemitermVec_fvarVec n 0) (by rw [hn]; exact IsSemiformula.and.mpr ⟨hl,hr⟩),
    substs_and hl.isUFormula hr.isUFormula]

theorem open_mergedOr_code {v w n p q : M}
    (hp : IsSemiformula ℒₒᵣ (len v+n) p) (hq : IsSemiformula ℒₒᵣ (len w+n) q) :
    let o := tags (schedule v w)
    let L := qVecBy (len o) (fvarVec n)
    subst ℒₒᵣ (fvarVec n) (mergedOr v w n p q) =
      wrap o (subst ℒₒᵣ L (leftBody v w n p) ^⋎ subst ℒₒᵣ L (rightBody v w n q)) := by
  let o := tags (schedule v w)
  have hl : IsSemiformula ℒₒᵣ (len v+len w+n) (leftBody v w n p) := hp.subst (leftMatrix_slots v w n)
  have hr : IsSemiformula ℒₒᵣ (len v+len w+n) (rightBody v w n q) := hq.subst (rightMatrix_slots v w n)
  have hn : n+len o = len v+len w+n := by
    dsimp [o]
    rw [tags_len,schedule_len,add_comm]
  change subst ℒₒᵣ (fvarVec n) (wrap o (leftBody v w n p ^⋎ rightBody v w n q)) = _
  rw [subst_wrap_mixed o (isSemitermVec_fvarVec n 0) (by rw [hn]; exact IsSemiformula.or.mpr ⟨hl,hr⟩),
    substs_or hl.isUFormula hr.isUFormula]

end TruthLib.RigidityArithmeticUpper.SatBlock
