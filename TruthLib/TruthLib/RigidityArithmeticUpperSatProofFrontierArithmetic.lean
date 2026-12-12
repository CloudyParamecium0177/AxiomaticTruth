import TruthLib.RigidityArithmeticUpperSatProofMixedVec

/-! Capture invariant for any fixed schedule-position map. Consumed names are
reverse chronological, exactly matching the native free operation:
fresh zero for the current binder, shift once for each old name. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 500000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

variable (pos : M → M → M)

/-- Use original de Bruijn index j. Pending local indices stay literally
bound; consumed local indices are transported to the exact scheduled
global free name; original ambient indices are shifted by the full
number of global openings. -/
noncomputable def frontierSlot (o off old used i j : M) : M := by
  classical
  exact if j < old-used then ^#j
    else if j < old then ^&(i-(pos o (off+(old-(j+1)))+1))
    else ^&(i+(j-old))

theorem frontierSlot_pending {o off old used i j : M} (h : j < old-used) :
    frontierSlot pos o off old used i j = ^#j := by
  simp [frontierSlot,h]

theorem frontierSlot_consumed {o off old used i j : M} (h₁ : old-used ≤ j) (h₂ : j < old) :
    frontierSlot pos o off old used i j = ^&(i-(pos o (off+(old-(j+1)))+1)) := by
  simp [frontierSlot,not_lt.mpr h₁,h₂]

theorem frontierSlot_ambient {o off old used i j : M} (h : old ≤ j) :
    frontierSlot pos o off old used i j = ^&(i+(j-old)) := by
  simp [frontierSlot,not_lt.mpr h,not_lt.mpr ((Arithmetic.sub_le_self _ _).trans h)]

theorem frontierSlot_typed (o off old used i j : M) :
    IsSemiterm ℒₒᵣ (old-used) (frontierSlot pos o off old used i j) := by
  rcases lt_or_ge j (old-used) with h | h
  · rw [frontierSlot_pending pos h]
    exact IsSemiterm.bvar.mpr h
  · rcases lt_or_ge j old with hj | hj
    · simp [frontierSlot_consumed pos h hj]
    · simp [frontierSlot_ambient pos hj]

private theorem reverse_succ {i r : M} (hr : r < i) :
    i-(r+1)+1 = i+1-(r+1) := by
  have hp : r+1 ≤ i := lt_iff_succ_le.mp hr
  calc
    i-(r+1)+1 = (i-(r+1)+1+(r+1))-(r+1) := by simp
    _ = i+1-(r+1) := by rw [add_right_comm,Arithmetic.sub_add_self_of_le hp]

/-- All pending bound coordinates survive untouched on an unselected
side, without a bound on how many remain. Both old free-name classes
are shifted exactly one, not reindexed by the other side's local count. -/
theorem frontierSlot_unselected {o off old used i j : M}
    (hPos : ∀ j, old-used ≤ j → j<old → pos o (off+(old-(j+1))) < i) :
    termShift ℒₒᵣ (frontierSlot pos o off old used i j) =
      frontierSlot pos o off old used (i+1) j := by
  rcases lt_or_ge j (old-used) with hj | hj
  · rw [frontierSlot_pending pos hj,frontierSlot_pending pos hj,termShift_bvar]
  · rcases lt_or_ge j old with h | h
    · rw [frontierSlot_consumed pos hj h,frontierSlot_consumed pos hj h,termShift_fvar,reverse_succ (hPos j hj h)]
    · rw [frontierSlot_ambient pos h,frontierSlot_ambient pos h,termShift_fvar,add_right_comm]

/-- The formerly outermost bound variable is exactly the newly-zero
free coordinate on the selected side. -/
theorem frontierSlot_new {o off old used i : M} (hu : used < old)
    (hPos : pos o (off+used) = i) :
    frontierSlot pos o off old (used+1) (i+1) (old-(used+1)) = ^&(0:M) := by
  have hult : old-(used+1) < old := by
    have he : old-(used+1)+1 = old-used := by
      simpa using (Arithmetic.sub_succ_add_succ hu (0:M))
    exact (lt_add_one _).trans_le (he.trans_le (Arithmetic.sub_le_self _ _))
  have hIndex : old-(old-(used+1)+1) = used := by
    apply Arithmetic.sub_remove_left
    have he : old-(used+1)+1 = old-used := by
      simpa using (Arithmetic.sub_succ_add_succ hu (0:M))
    rw [he,add_comm,tsub_add_cancel_of_le hu.le]
  rw [frontierSlot_consumed pos le_rfl hult,hIndex,hPos,tsub_self]


/-- Native fresh opening under an arbitrarily long mixed suffix:
all old pending bound indices are copied; the removed outer slot
is replaced by the first free name, not by a witness numeral. -/
noncomputable def frontierFreshVec (r : M) : M := qVecBy r ?[^&0]

theorem frontierFreshVec_typed (r : M) :
    IsSemitermVec ℒₒᵣ (r+1) r (frontierFreshVec r) := by
  simpa [frontierFreshVec,add_comm] using
    qVecBy_typed (by simp : IsSemitermVec ℒₒᵣ (1:M) 0 ?[^&0]) r

theorem frontierFreshVec_pending (r j : M) (h : j<r) :
    (frontierFreshVec r).[j] = ^#j := by
  suffices ∀ r j : M, j<r → (frontierFreshVec r).[j] = ^#j from this r j h
  intro r
  induction r using ISigma1.pi1_succ_induction
  · unfold frontierFreshVec
    definability
  case zero => simp
  case succ r ih =>
    intro j hj
    have hv := (frontierFreshVec_typed r).isUTerm
    rw [frontierFreshVec,qVecBy_succ]
    rcases zero_or_succ j with rfl | ⟨j,rfl⟩
    · simp [Bootstrapping.qVec]
    · have h : j<r := by simpa using hj
      rw [Bootstrapping.qVec,nth_adjoin_succ]
      change (termBShiftVec ℒₒᵣ (len (frontierFreshVec r)) (frontierFreshVec r)).[j] = ^#(j+1)
      rw [←hv.lh,nth_termBShiftVec hv (h.trans (lt_add_one r))]
      rw [ih j h,termBShift_bvar]

theorem frontierFreshVec_last (r : M) : (frontierFreshVec r).[r] = ^&(0:M) := by
  induction r using ISigma1.sigma1_succ_induction
  · unfold frontierFreshVec
    definability
  case zero => simp [frontierFreshVec]
  case succ r ih =>
    have hv := (frontierFreshVec_typed r).isUTerm
    rw [frontierFreshVec,qVecBy_succ,Bootstrapping.qVec,nth_adjoin_succ]
    change (termBShiftVec ℒₒᵣ (len (frontierFreshVec r)) (frontierFreshVec r)).[r] = ^&0
    rw [←hv.lh,nth_termBShiftVec hv (lt_add_one r)]
    rw [ih,termBShift_fvar]

/-- Selected-side coordinate conversion, including the fresh variable,
every still-pending bound coordinate, older consumed variables, and
all original ambient coordinates. The qVec is lifted through the
actual number of still-pending binders. -/
theorem frontierSlot_selected {o off old used i j : M} (hu : used<old)
    (hPos : pos o (off+used)=i)
    (hOld : ∀ j, old-used ≤ j → j<old → pos o (off+(old-(j+1)))<i) :
    termSubst ℒₒᵣ (frontierFreshVec (old-(used+1))) (termShift ℒₒᵣ (frontierSlot pos o off old used i j)) =
      frontierSlot pos o off old (used+1) (i+1) j := by
  let r := old-(used+1)
  have hr : r+1 = old-used := by
    simpa [r] using (Arithmetic.sub_succ_add_succ hu (0:M))
  rcases lt_trichotomy j r with h | rfl | h
  · have h' : j < old-used := hr ▸ (h.trans (lt_add_one r))
    rw [frontierSlot_pending pos h',frontierSlot_pending pos h,termShift_bvar,termSubst_bvar,
      frontierFreshVec_pending _ _ h]
  · have h' : r < old-used := hr ▸ lt_add_one r
    rw [frontierSlot_pending pos h',termShift_bvar,termSubst_bvar,frontierFreshVec_last,
      frontierSlot_new pos hu hPos]
  · have h' : old-used ≤ j := hr ▸ lt_iff_succ_le.mp h
    rcases lt_or_ge j old with hj | hj
    · rw [frontierSlot_consumed pos h' hj,frontierSlot_consumed pos h.le hj,termShift_fvar,
        termSubst_fvar,reverse_succ (hOld j h' hj)]
    · rw [frontierSlot_ambient pos hj,frontierSlot_ambient pos hj,termShift_fvar,termSubst_fvar,add_right_comm]

end TruthLib.RigidityArithmeticUpper.SatBlock
