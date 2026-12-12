import TruthLib.RigidityArithmeticUpperSatProofFrontierArithmetic
import TruthLib.RigidityArithmeticUpperPrefixMergeAgreement

/-! Capture invariant for the actual merge frontier. Consumed names are
reverse chronological, exactly matching the native free operation:
fresh zero for the current binder, shift once for each old name. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 500000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem position_at_stage {v w k j : M} (hk : k < len v+len w)
    (hj : slot (schedule v w).[k] = j) : position (schedule v w) j = k := by
  have h : k < len (schedule v w) := by rwa [schedule_len]
  obtain ⟨h',h''⟩ := position_spec (schedule v w) j ⟨k,h,hj⟩
  exact schedule_slot_injective h' h (h''.trans hj.symm)

/-- The coordinate of the next binder is literally the current global
position, not just at or after that position. The theorem works even
if the previous frontier chose the same side. -/
theorem left_frontier_selected_position {v w i : M} (hi : i < len v+len w)
    (he : (schedule v w).[i] = entry (left (stage v w i)) v.[left (stage v w i)]) :
    position (schedule v w) (left (stage v w i)) = i :=
  position_at_stage hi (by rw [he,slot_entry])

theorem right_frontier_selected_position {v w i : M} (hi : i < len v+len w)
    (he : (schedule v w).[i] = entry (len v+right (stage v w i)) w.[right (stage v w i)]) :
    position (schedule v w) (len v+right (stage v w i)) = i :=
  position_at_stage hi (by rw [he,slot_entry])

private theorem old_ordinal_already_consumed {old used j : M}
    (hu : used ≤ old) (h : old-used ≤ j) (hj : j<old) :
    old-(j+1) < used := by
  apply (Arithmetic.tsub_lt_iff_left (lt_iff_succ_le.mp hj)).mpr
  have he : old-used+used = old := tsub_add_cancel_of_le hu
  have hle : old ≤ j+used := by
    rw [←he]
    simpa only [add_comm] using add_le_add_right h used
  have ht : j+used < (j+1)+used := by simpa only [add_comm] using add_lt_add_right (lt_add_one j) used
  exact (hle.trans_lt ht).trans_le (by rw [add_comm])

/-- Actual scheduled left-side old names are already established at
the current frontier. No converse or artificial rank bound is used. -/
theorem frontier_left_old_position {v w i j : M} (h : i ≤ len v+len w)
    (hJ : len v-left (stage v w i) ≤ j) (hj : j < len v) :
    position (schedule v w) (0+(len v-(j+1))) < i := by
  rw [zero_add]
  exact stage_position_left v w i _ h
    (old_ordinal_already_consumed (stage_consumption v w i h).1 hJ hj)

theorem frontier_right_old_position {v w i j : M} (h : i ≤ len v+len w)
    (hJ : len w-right (stage v w i) ≤ j) (hj : j < len w) :
    position (schedule v w) (len v+(len w-(j+1))) < i :=
  stage_position_right v w i _ h
    (old_ordinal_already_consumed (stage_consumption v w i h).2.1 hJ hj)

/-- The actual left-selected schedule transition, simultaneously
preserving every coordinate of the right formula. -/
theorem frontier_step_left {v w i j : M} (hi : i < len v+len w)
    (hl : left (stage v w i) < len v)
    (hl' : left (stage v w (i+1)) = left (stage v w i)+1)
    (hr' : right (stage v w (i+1)) = right (stage v w i))
    (he : (schedule v w).[i] = entry (left (stage v w i)) v.[left (stage v w i)]) :
    (termSubst ℒₒᵣ (frontierFreshVec (len v-(left (stage v w i)+1)))
      (termShift ℒₒᵣ (frontierSlot position (schedule v w) 0 (len v) (left (stage v w i)) i j)) =
      frontierSlot position (schedule v w) 0 (len v) (left (stage v w (i+1))) (i+1) j) ∧
    (termShift ℒₒᵣ (frontierSlot position (schedule v w) (len v) (len w) (right (stage v w i)) i j) =
      frontierSlot position (schedule v w) (len v) (len w) (right (stage v w (i+1))) (i+1) j) := by
  rw [hl',hr']
  exact ⟨frontierSlot_selected position hl (by simpa using left_frontier_selected_position hi he)
    (fun _ h hh => frontier_left_old_position hi.le h hh),
    frontierSlot_unselected position (fun _ h hh => frontier_right_old_position hi.le h hh)⟩

/-- Mirror of the actual left-selected schedule transition, with the
literal right global offset len(v), not a fresh offset guessed locally. -/
theorem frontier_step_right {v w i j : M} (hi : i < len v+len w)
    (hr : right (stage v w i) < len w)
    (hl' : left (stage v w (i+1)) = left (stage v w i))
    (hr' : right (stage v w (i+1)) = right (stage v w i)+1)
    (he : (schedule v w).[i] = entry (len v+right (stage v w i)) w.[right (stage v w i)]) :
    (termShift ℒₒᵣ (frontierSlot position (schedule v w) 0 (len v) (left (stage v w i)) i j) =
      frontierSlot position (schedule v w) 0 (len v) (left (stage v w (i+1))) (i+1) j) ∧
    (termSubst ℒₒᵣ (frontierFreshVec (len w-(right (stage v w i)+1)))
      (termShift ℒₒᵣ (frontierSlot position (schedule v w) (len v) (len w) (right (stage v w i)) i j)) =
      frontierSlot position (schedule v w) (len v) (len w) (right (stage v w (i+1))) (i+1) j) := by
  rw [hl',hr']
  exact ⟨frontierSlot_unselected position (fun _ h hh => frontier_left_old_position hi.le h hh),
    frontierSlot_selected position hr (right_frontier_selected_position hi he)
      (fun _ h hh => frontier_right_old_position hi.le h hh)⟩

end TruthLib.RigidityArithmeticUpper.SatBlock
