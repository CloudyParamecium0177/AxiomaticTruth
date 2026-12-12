import TruthLib.RigidityArithmeticUpperSatScheduleTail

/-! Exact rebasing of the stable coded schedule after the first
complete homogeneous block, including actual old slot identities. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open Classical
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def mergeChooseLeft (v w i j : M) : Prop :=
  len w ≤ j ∨ (i < len v ∧ level v i ≤ level w j)

theorem mergeStep_choose (v w z : M) :
    step v w z = if mergeChooseLeft v w (left z) (right z) then
      state (left z+1) (right z) (concat (output z) (entry (left z) v.[left z]))
    else state (left z) (right z+1) (concat (output z) (entry (len v+right z) w.[right z])) := by
  classical
  rfl

theorem len_eq_runs_add_tail (b v : M) : len v = run b v+len (rest b v) := by
  rw [rest_len,add_comm,tsub_add_cancel_of_le (run_bound b v)]

theorem mergeChoice_rebase {b v w : M} (hV : v=0 ∨ v.[0]=b) (hW : w=0 ∨ w.[0]=b)
    (i j : M) :
    mergeChooseLeft v w (run b v+i) (run b w+j) ↔
      mergeChooseLeft (rest b v) (rest b w) i j := by
  have hleft : run b v+i < len v ↔ i < len (rest b v) := by
    nth_rw 1 [len_eq_runs_add_tail b v]
    exact add_lt_add_iff_left (run b v)
  have hright : len w ≤ run b w+j ↔ len (rest b w) ≤ j := by
    nth_rw 1 [len_eq_runs_add_tail b w]
    exact add_le_add_iff_left (run b w)
  by_cases hj : j < len (rest b w)
  · rw [mergeChooseLeft,mergeChooseLeft,hright,hleft]
    simp only [not_le_of_gt hj,false_or]
    apply and_congr_right
    intro hi
    have hv : v ≠ 0 := by intro he; simp [he] at hi
    have hw : w ≠ 0 := by intro he; simp [he] at hj
    rw [level_rest_shift hv (hV.resolve_left hv),level_rest_shift hw (hW.resolve_left hw)]
    exact add_le_add_iff_right (1:M)
  · simp [mergeChooseLeft,hright,le_of_not_gt hj]

theorem mergeStage_rebase {b v w : M} (hV : v=0 ∨ v.[0]=b) (hW : w=0 ∨ w.[0]=b)
    (k : M) :
    let rv := rest b v
    let rw := rest b w
    let z := stage v w (run b v+run b w+k)
    let z' := stage rv rw k
    left z = run b v+left z' ∧ right z = run b w+right z' := by
  suffices ∀ j : M,
    left (stage v w (run b v+run b w+j)) = run b v+left (stage (rest b v) (rest b w) j) ∧
    right (stage v w (run b v+run b w+j)) = run b w+right (stage (rest b v) (rest b w) j) from this k
  apply ISigma1.sigma1_succ_induction
  · definability
  · simpa using merge_stage_right_run hV (k := run b w) le_rfl
  · intro j ih
    obtain ⟨hl,hr⟩ := ih
    let z := stage v w (run b v+run b w+j)
    let z' := stage (rest b v) (rest b w) j
    have he : mergeChooseLeft v w (left z) (right z) ↔
        mergeChooseLeft (rest b v) (rest b w) (left z') (right z') := by
      change mergeChooseLeft v w (left (stage v w (run b v+run b w+j)))
        (right (stage v w (run b v+run b w+j))) ↔ _
      rw [hl,hr]
      exact mergeChoice_rebase hV hW _ _
    rw [←add_assoc,stage_succ,stage_succ,mergeStep_choose,mergeStep_choose]
    change left (if mergeChooseLeft v w (left z) (right z) then _ else _) = _ ∧
      right (if mergeChooseLeft v w (left z) (right z) then _ else _) = _
    by_cases ho : mergeChooseLeft (rest b v) (rest b w) (left z') (right z')
    · have hn := he.mpr ho
      simp only [ite_eq_left hn,left_state,right_state]
      rw [hl,hr,add_assoc]
      have hs : mergeChooseLeft (rest b v) (rest b w) (left (stage (rest b v) (rest b w) j))
          (right (stage (rest b v) (rest b w) j)) := ho
      rw [ite_eq_left hs,left_state,right_state]
      exact ⟨rfl,rfl⟩
    · have hn := fun h => ho (he.mp h)
      simp only [ite_eq_right hn,left_state,right_state]
      rw [hl,hr,add_assoc]
      have hs : ¬mergeChooseLeft (rest b v) (rest b w) (left (stage (rest b v) (rest b w) j))
          (right (stage (rest b v) (rest b w) j)) := ho
      rw [ite_eq_right hs,left_state,right_state]
      exact ⟨rfl,rfl⟩

/-- Undo tail-local slot numbers using the unchanged two old slot ranges. -/
noncomputable def mergeUnbaseSlot (b v w k : M) : M :=
  if k < len (rest b v) then run b v+k
  else len v+run b w+(k-len (rest b v))

theorem mergeTail_entry {b v w k : M} (hV : v=0 ∨ v.[0]=b) (hW : w=0 ∨ w.[0]=b)
    (hk : k < len (rest b v)+len (rest b w)) :
    let tail := (schedule (rest b v) (rest b w)).[k]
    (schedule v w).[run b v+run b w+k] = entry (mergeUnbaseSlot b v w (slot tail)) (tag tail) := by
  let s := run b v+run b w
  let rv := rest b v
  let rw := rest b w
  have hsum : len v+len w = s+(len rv+len rw) := by
    nth_rw 1 [len_eq_runs_add_tail b v,len_eq_runs_add_tail b w]
    dsimp [s,rv,rw]
    ac_rfl
  have hidx : s+k < len v+len w := by rw [hsum]; simpa [add_comm] using add_lt_add_left hk s
  obtain ⟨hl,hr⟩ := mergeStage_rebase hV hW k
  obtain ⟨hl',hr'⟩ := mergeStage_rebase hV hW (k+1)
  change (schedule v w).[s+k] = _
  have hnext := stage_next v w (s+k) hidx
  have hp := stage_next rv rw k hk
  dsimp only at hnext hp hl hr hl' hr'
  rcases hnext with ⟨hlo,hlo',hro,hentry⟩ | ⟨hro,hlo,hro',hentry⟩
  · rcases hp with ⟨hlt,hlt',hrt,ht⟩ | ⟨_,hlt,_,_⟩
    · rw [hentry,ht,slot_entry,tag_entry,mergeUnbaseSlot,ite_eq_left hlt,hl]
      rw [←suffix_nth_shift (run_bound b v)]
      rfl
    · rw [show s+k+1 = s+(k+1) by ac_rfl,hl',hl,hlt,add_assoc] at hlo'
      have ht := add_left_cancel hlo'
      exact ((ne_of_lt (lt_add_one _)) ht).elim
  · rcases hp with ⟨_,_,hrt,_⟩ | ⟨hlt,hlt',hrt,ht⟩
    · rw [show s+k+1 = s+(k+1) by ac_rfl,hr',hr,hrt,add_assoc] at hro'
      have ht := add_left_cancel hro'
      exact ((ne_of_lt (lt_add_one _)) ht).elim
    · rw [hentry,ht,tag_entry,slot_entry,mergeUnbaseSlot,ite_eq_right]
      · rw [add_tsub_cancel_left,hr,add_assoc,←suffix_nth_shift (run_bound b w)]
        rfl
      · exact not_lt_of_ge (le_add_right le_rfl)

theorem merge_tail_tags {b v w : M} (hV : v=0 ∨ v.[0]=b) (hW : w=0 ∨ w.[0]=b) :
    rest b (tags (schedule v w)) = tags (schedule (rest b v) (rest b w)) := by
  have hsum : len v+len w =
      run b v+run b w+(len (rest b v)+len (rest b w)) := by
    nth_rw 1 [len_eq_runs_add_tail b v,len_eq_runs_add_tail b w]
    ac_rfl
  have hlens : len (rest b (tags (schedule v w))) =
      len (tags (schedule (rest b v) (rest b w))) := by
    simp only [rest_len,merge_run_exact hV,tags_len,schedule_len]
    nth_rw 1 [hsum]
    simpa only [rest_len] using add_tsub_cancel_left (run b v+run b w) (len (rest b v)+len (rest b w))
  apply nth_ext hlens
  intro k hk
  have hfull : run b v+run b w ≤ len (tags (schedule v w)) := by
    simpa only [tags_len,schedule_len] using add_le_add (run_bound b v) (run_bound b w)
  have ht := merge_run_exact (w := w) hV
  have hlt : k < len (rest b v)+len (rest b w) := by
    rw [rest_len,ht,tags_len,schedule_len,hsum,add_tsub_cancel_left] at hk
    exact hk
  have hlfull : run b v+run b w+k < len (schedule v w) := by
    rw [schedule_len,hsum]; simpa [add_comm] using add_lt_add_left hlt (run b v+run b w)
  have hktrim : k < len (schedule (rest b v) (rest b w)) := by rwa [schedule_len]
  change (suffix (tags (schedule v w)) (run b (tags (schedule v w)))).[k] = _
  rw [ht,suffix_nth_shift hfull,tags_nth hlfull,tags_nth hktrim]
  rw [mergeTail_entry hV hW hlt,tag_entry]

end TruthLib.RigidityArithmeticUpper.SatBlock
