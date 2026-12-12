import TruthLib.RigidityArithmeticUpperSatMergeProjection
import TruthLib.RigidityArithmeticUpperSatScheduleRebase

/-! Compatibility of the actual merger's tuple projection with
its complete leading block and rebased tail. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem merge_position_of_slot {v w k j : M} (hk : k < len (schedule v w))
    (hj : slot (schedule v w).[k] = j) : position (schedule v w) j = k := by
  have h := position_spec _ _ ⟨k,hk,hj⟩
  exact schedule_slot_injective h.1 hk (h.2.trans hj.symm)

@[simp] theorem projectLeft_len (v w u : M) : len (projectLeft v w u) = len v :=
  projectBound_len (schedule_covers_left v w)

@[simp] theorem projectRight_len (v w u : M) : len (projectRight v w u) = len w :=
  projectBound_len (schedule_covers_right v w)

theorem projectLeft_nth_outer {v w u j : M} (hj : j < len v) :
    (projectLeft v w u).[dvSlot (len v) j] =
      u.[dvSlot (len (schedule v w)) (position (schedule v w) j)] := by
  simpa [projectLeft] using projectBound_nth_outer (schedule_covers_left v w) (u := u) hj

theorem projectRight_nth_outer {v w u j : M} (hj : j < len w) :
    (projectRight v w u).[dvSlot (len w) j] =
      u.[dvSlot (len (schedule v w)) (position (schedule v w) (len v+j))] := by
  exact projectBound_nth_outer (schedule_covers_right v w) hj

theorem schedule_len_from_runs (b v w : M) :
    len (schedule v w) =
      (run b v+run b w)+len (schedule (rest b v) (rest b w)) := by
  simp only [schedule_len]
  nth_rw 1 [len_eq_runs_add_tail b v,len_eq_runs_add_tail b w]
  ac_rfl

theorem mergeProj_left_tail {b v w t uₗ uᵣ : M}
    (hV : v=0 ∨ v.[0]=b) (hW : w=0 ∨ w.[0]=b)
    (ht : len t = len (schedule (rest b v) (rest b w)))
    (hₗ : len uₗ = run b v) (hᵣ : len uᵣ = run b w) :
    projectLeft v w (append t (append uᵣ uₗ)) =
      append (projectLeft (rest b v) (rest b w) t) uₗ := by
  let v' := rest b v
  let w' := rest b w
  let s := run b v+run b w
  let o := schedule v w
  let o' := schedule v' w'
  let q := projectLeft v' w' t
  have H₀ : len o = s+len o' := schedule_len_from_runs b v w
  have H₁ : len v = run b v+len v' := len_eq_runs_add_tail b v
  have H₂ : len q = len v' := projectLeft_len _ _ _
  apply nth_ext' (len v) (projectLeft_len _ _ _) (by rw [append_len,H₂,hₗ,H₁,add_comm])
  intro i hi
  let j := dvSlot (len v) i
  have hj : j < len v := dvSlot_lt hi
  have e : dvSlot (len v) j = i := dvSlot_invol hi
  rw [←e,projectLeft_nth_outer hj]
  change (append t (append uᵣ uₗ)).[dvSlot (len o) (position o j)] =
    (append q uₗ).[dvSlot (len v) j]
  by_cases h : j < run b v
  · have h₀ : j < s := h.trans_le (le_add_right le_rfl)
    have h₁ : j < len o := h₀.trans_le (H₀.symm ▸ le_add_right le_rfl)
    have hs : slot o.[j] = j := by simp [o,merge_run_left_slot h]
    have hp : position o j = j := merge_position_of_slot h₁ hs
    have hd₀ : dvSlot (len o) j = len t+(len uᵣ+dvSlot (run b v) j) := by
      rw [H₀,dvSlot_append_front h₀,←ht,hᵣ]
      unfold s
      rw [dvSlot_append_front h]
    have hd₁ : dvSlot (len v) j = len q+dvSlot (run b v) j := by
      rw [H₁,dvSlot_append_front h,H₂]
    rw [hp,hd₀,hd₁,append_nth_old,append_nth_old,append_nth_old]
  · obtain ⟨k,hk⟩ := exists_add_of_le (le_of_not_gt h)
    have hk' : k < len v' := by
      rw [hk,H₁] at hj
      exact lt_of_add_lt_add_left hj
    let n := position o' k
    obtain ⟨hn,hnslot⟩ := position_spec o' k (by simpa [o'] using schedule_covers_left v' w' k hk')
    have hn' : n < len v'+len w' := by simpa [o',schedule_len,n] using hn
    have hord : s+n < len o := by
      rw [H₀]
      exact add_lt_add_of_le_of_lt (le_refl s) hn
    have htrans := mergeTail_entry hV hW hn'
    change o.[s+n] = entry (mergeUnbaseSlot b v w (slot o'.[n])) (tag o'.[n]) at htrans
    have hnslot' : slot o'.[n] = k := hnslot
    have hslot : slot o.[s+n] = j := by
      rw [htrans,slot_entry,hnslot',mergeUnbaseSlot,ite_eq_left hk',hk]
    have hpos : position o j = s+n := merge_position_of_slot hord hslot
    have hix : dvSlot (len v) j = dvSlot (len v') k := by rw [hk,H₁,dvSlot_append_tail]
    have hibo : dvSlot (len o) (position o j) = dvSlot (len o') n := by
      rw [hpos,H₀,dvSlot_append_tail]
    rw [hix,hibo,append_nth_new _ _ _ (ht.symm ▸ dvSlot_lt hn),
      append_nth_new _ _ _ (H₂.symm ▸ dvSlot_lt hk')]
    exact (projectLeft_nth_outer hk').symm

theorem mergeProj_right_tail {b v w t uₗ uᵣ : M}
    (hV : v=0 ∨ v.[0]=b) (hW : w=0 ∨ w.[0]=b)
    (ht : len t = len (schedule (rest b v) (rest b w)))
    (hᵣ : len uᵣ = run b w) :
    projectRight v w (append t (append uᵣ uₗ)) =
      append (projectRight (rest b v) (rest b w) t) uᵣ := by
  let v' := rest b v
  let w' := rest b w
  let s := run b v+run b w
  let o := schedule v w
  let o' := schedule v' w'
  let q := projectRight v' w' t
  have H₀ : len o = s+len o' := schedule_len_from_runs b v w
  have H₁ : len w = run b w+len w' := len_eq_runs_add_tail b w
  have H₂ : len q = len w' := projectRight_len _ _ _
  apply nth_ext' (len w) (projectRight_len _ _ _) (by rw [append_len,H₂,hᵣ,H₁,add_comm])
  intro i hi
  let j := dvSlot (len w) i
  have hj : j < len w := dvSlot_lt hi
  have e : dvSlot (len w) j = i := dvSlot_invol hi
  rw [←e,projectRight_nth_outer hj]
  change (append t (append uᵣ uₗ)).[dvSlot (len o) (position o (len v+j))] =
    (append q uᵣ).[dvSlot (len w) j]
  by_cases h : j < run b w
  · have h₀ : run b v+j < s := by
      unfold s
      simpa [add_comm] using add_lt_add_left h (run b v)
    have h₁ : run b v+j < len o := h₀.trans_le (H₀.symm ▸ le_add_right le_rfl)
    have hs : slot o.[run b v+j] = len v+j := by simp [o,merge_run_right_slot hV h]
    have hp : position o (len v+j) = run b v+j := merge_position_of_slot h₁ hs
    have hd₀ : dvSlot (len o) (run b v+j) = len t+dvSlot (run b w) j := by
      rw [H₀,dvSlot_append_front h₀,←ht]
      unfold s
      rw [dvSlot_append_tail]
    have hd₁ : dvSlot (len w) j = len q+dvSlot (run b w) j := by
      rw [H₁,dvSlot_append_front h,H₂]
    rw [hp,hd₀,hd₁,append_nth_old,
      append_nth_new _ _ _ (hᵣ.symm ▸ dvSlot_lt h),append_nth_old]
  · obtain ⟨k,hk⟩ := exists_add_of_le (le_of_not_gt h)
    have hk' : k < len w' := by
      rw [hk,H₁] at hj
      exact lt_of_add_lt_add_left hj
    let n := position o' (len v'+k)
    obtain ⟨hn,hnslot⟩ := position_spec o' (len v'+k) (schedule_covers_right v' w' k hk')
    have hn' : n < len v'+len w' := by simpa [o',schedule_len,n] using hn
    have hord : s+n < len o := by
      rw [H₀]
      exact add_lt_add_of_le_of_lt (le_refl s) hn
    have htrans := mergeTail_entry hV hW hn'
    change o.[s+n] = entry (mergeUnbaseSlot b v w (slot o'.[n])) (tag o'.[n]) at htrans
    have hnslot' : slot o'.[n] = len v'+k := hnslot
    have hslot : slot o.[s+n] = len v+j := by
      rw [htrans,slot_entry,hnslot',mergeUnbaseSlot,ite_eq_right,
        add_tsub_cancel_left,hk,add_assoc]
      exact not_lt_of_ge (le_add_right le_rfl)
    have hpos : position o (len v+j) = s+n := merge_position_of_slot hord hslot
    have hix : dvSlot (len w) j = dvSlot (len w') k := by rw [hk,H₁,dvSlot_append_tail]
    have hibo : dvSlot (len o) (position o (len v+j)) = dvSlot (len o') n := by
      rw [hpos,H₀,dvSlot_append_tail]
    rw [hix,hibo,append_nth_new _ _ _ (ht.symm ▸ dvSlot_lt hn),
      append_nth_new _ _ _ (H₂.symm ▸ dvSlot_lt hk')]
    exact (projectRight_nth_outer hk').symm

end TruthLib.RigidityArithmeticUpper.SatBlock
