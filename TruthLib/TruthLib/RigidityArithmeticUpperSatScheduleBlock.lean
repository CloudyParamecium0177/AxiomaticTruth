import TruthLib.RigidityArithmeticUpperSatCutoff
import TruthLib.RigidityArithmeticUpperPrefixMergeAgreement
import TruthLib.RigidityArithmeticUpperPrefixMergeRank

/-! The actual stable merge, when the operands start at its chosen
polarity, consumes exactly both leading homogeneous (possibly empty)
runs. Its first emitted slots are the left run followed by the right
run. The rebased tail and environment theorem is separate. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem level_zero_in_run (b v i : M) (hi : i < run b v) : level v i = 0 := by
  suffices ∀ i : M, i < run b v → level v i = 0 from this _ hi
  apply ISigma1.sigma1_succ_induction
  · definability
  · simp [level]
  · intro j ih hj
    have hp : j < run b v := (lt_add_one j).trans hj
    rw [level_succ (hj.trans_le (run_bound _ _)),run_initial _ _ _ hp,
      run_initial _ _ _ hj,ite_eq_left rfl,ih hp]

theorem run_pos_of_head {b v : M} (hv : v ≠ 0) (hh : v.[0] = b) : 0 < run b v := by
  rcases nil_or_adjoin v with h | ⟨x,w,rfl⟩
  · exact (hv h).elim
  · have he : x=b := by simpa using hh
    simp [he]

theorem level_pos_at_run {b v : M} (hh : v.[0] = b) (hv : run b v < len v) :
    0 < level v (run b v) := by
  have hn : v ≠ 0 := by intro he; simp [he] at hv
  obtain ⟨j,hej⟩ := zero_or_succ (run b v) |>.resolve_left (ne_of_gt (run_pos_of_head hn hh))
  have hj : j < run b v := hej ▸ lt_add_one j
  have hb := run_boundary b v hv
  have he : v.[j] ≠ v.[j+1] := by
    intro h
    rw [run_initial _ _ _ hj,←hej] at h
    exact hb h.symm
  rw [hej,level_succ (hej ▸ hv),ite_eq_right he,level_zero_in_run b v j hj]
  simp

theorem merge_stage_left_run {b v w k : M} (hk : k ≤ run b v) :
    left (stage v w k) = k ∧ right (stage v w k) = 0 := by
  suffices ∀ k : M, k ≤ run b v → left (stage v w k) = k ∧ right (stage v w k) = 0 from this _ hk
  apply ISigma1.sigma1_succ_induction
  · definability
  · simp
  · intro i ih hi
    have hr : i < run b v := lt_iff_succ_le.mpr hi
    obtain ⟨hl,hh⟩ := ih hr.le
    rw [stage_succ,step]
    split_ifs with hc
    · simp [hl,hh]
    · exfalso
      apply hc
      change len w ≤ right (stage v w i) ∨ (left (stage v w i) < len v ∧
        level v (left (stage v w i)) ≤ level w (right (stage v w i)))
      rw [hl,hh,level_zero_in_run _ _ _ hr]
      exact Or.inr ⟨hr.trans_le (run_bound _ _),Arithmetic.zero_le _⟩

theorem merge_stage_right_run {b v w k : M} (hV : v=0 ∨ v.[0]=b) (hk : k ≤ run b w) :
    left (stage v w (run b v+k)) = run b v ∧ right (stage v w (run b v+k)) = k := by
  suffices ∀ k : M, k ≤ run b w → left (stage v w (run b v+k)) = run b v ∧
      right (stage v w (run b v+k)) = k from this _ hk
  apply ISigma1.sigma1_succ_induction
  · definability
  · simpa using merge_stage_left_run (b := b) (v := v) (w := w) (k := run b v) le_rfl
  · intro i ih hi
    have hr : i < run b w := lt_iff_succ_le.mpr hi
    obtain ⟨hl,hh⟩ := ih hr.le
    rw [←add_assoc,stage_succ,step]
    split_ifs with hc
    · exfalso
      change len w ≤ right (stage v w (run b v+i)) ∨
        (left (stage v w (run b v+i)) < len v ∧
        level v (left (stage v w (run b v+i))) ≤ level w (right (stage v w (run b v+i)))) at hc
      rw [hl,hh,level_zero_in_run _ _ _ hr] at hc
      rcases hc with he | ⟨hV',hL⟩
      · exact (not_le_of_gt (hr.trans_le (run_bound _ _))) he
      · rcases hV with he | he
        · simp [he] at hV'
        · exact (not_le_of_gt (level_pos_at_run he hV')) hL
    · simp [hl,hh]

theorem merge_run_left_slot {b v w k : M} (hk : k < run b v) :
    (schedule v w).[k] = entry k v.[k] := by
  have hk' : k < len v+len w := hk.trans_le ((run_bound b v).trans (le_add_right le_rfl))
  obtain ⟨hl,hr⟩ := merge_stage_left_run (w := w) hk.le
  obtain ⟨hl',_⟩ := merge_stage_left_run (w := w) (lt_iff_succ_le.mp hk)
  rcases stage_next v w k hk' with ⟨_,_,_,he⟩ | ⟨_,he,_,_⟩
  · simpa only [hl] using he
  · rw [hl,hl'] at he
    exact ((ne_of_gt (lt_add_one k)) he).elim

theorem merge_run_right_slot {b v w k : M} (hV : v=0 ∨ v.[0]=b) (hk : k < run b w) :
    (schedule v w).[run b v+k] = entry (len v+k) w.[k] := by
  have hk' : run b v+k < len v+len w :=
    add_lt_add_of_le_of_lt (run_bound b v) (hk.trans_le (run_bound b w))
  obtain ⟨hl,hr⟩ := merge_stage_right_run hV hk.le
  obtain ⟨hl',_⟩ := merge_stage_right_run hV (lt_iff_succ_le.mp hk)
  rcases stage_next v w (run b v+k) hk' with ⟨_,he,_,_⟩ | ⟨_,_,_,he⟩
  · rw [add_assoc,hl,hl'] at he
    exact ((ne_of_lt (lt_add_one (run b v))) he).elim
  · simpa only [hr] using he

theorem run_eq_of_boundary {b v k : M} (hk : k ≤ len v)
    (hinit : ∀ i < k, v.[i] = b) (hstop : k < len v → v.[k] ≠ b) : run b v = k := by
  rcases lt_trichotomy (run b v) k with h | rfl | h
  · exact (run_boundary b v (h.trans_le hk) (hinit _ h)).elim
  · rfl
  · exact (hstop (h.trans_le (run_bound _ _)) (run_initial _ _ _ h)).elim

theorem merge_run_exact {b v w : M} (hV : v=0 ∨ v.[0]=b) :
    run b (tags (schedule v w)) = run b v+run b w := by
  have hlen : run b v+run b w ≤ len v+len w := add_le_add (run_bound _ _) (run_bound _ _)
  apply run_eq_of_boundary (by simpa [schedule_len] using hlen)
  · intro i hi
    have hL : i < len (schedule v w) := by rw [schedule_len]; exact hi.trans_le hlen
    rw [tags_nth hL]
    by_cases hv : i < run b v
    · rw [merge_run_left_slot hv,tag_entry,run_initial _ _ _ hv]
    · obtain ⟨j,rfl⟩ := exists_add_of_le (le_of_not_gt hv)
      have hj : j < run b w := lt_of_add_lt_add_left hi
      rw [merge_run_right_slot hV hj,tag_entry,run_initial _ _ _ hj]
  · intro hi
    have hb : run b v+run b w < len v+len w := by simpa [schedule_len] using hi
    rw [tags_nth (by simpa [schedule_len] using hb)]
    obtain ⟨hl,hr⟩ := merge_stage_right_run hV (k := run b w) le_rfl
    rcases stage_next v w _ hb with ⟨hleft,_,_,he⟩ | ⟨hright,_,_,he⟩
    · rw [he,tag_entry,hl]
      exact run_boundary b v (hl ▸ hleft)
    · rw [he,tag_entry,hr]
      exact run_boundary b w (hr ▸ hright)

end TruthLib.RigidityArithmeticUpper.SatBlock
