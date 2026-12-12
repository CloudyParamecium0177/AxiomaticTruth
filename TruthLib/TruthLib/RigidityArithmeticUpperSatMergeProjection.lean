import TruthLib.RigidityArithmeticUpperSatScheduleTail
import TruthLib.RigidityArithmeticUpperPrefixMergedMatrix

/-! Exact full-bound-tuple projection implemented by the native
capture maps of the literal normalized merger. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def dvSlot (k i : M) : M := k-(i+1)

theorem dvSlot_lt {k i : M} (hi : i < k) : dvSlot k i < k := by
  have h := Arithmetic.sub_succ_add_succ hi (0:M)
  have hh : dvSlot k i + 1 = k-i := by simpa [dvSlot] using h
  exact (lt_add_one _).trans_le (hh.trans_le (Arithmetic.sub_le_self _ _))

theorem dvSlot_add_eq {k i : M} (hi : i < k) : k = i+(dvSlot k i+1) := by
  have h : dvSlot k i+1 = k-i := by simpa [dvSlot] using Arithmetic.sub_succ_add_succ hi (0:M)
  rw [h,add_comm,tsub_add_cancel_of_le hi.le]

theorem dvSlot_invol {k i : M} (hi : i < k) : dvSlot k (dvSlot k i) = i :=
  Arithmetic.sub_remove_left (dvSlot_add_eq hi)

theorem dvSlot_append_front {i k : M} (hi : i < k) (l : M) :
    dvSlot (k+l) i = l+dvSlot k i := by
  apply Arithmetic.sub_remove_left
  calc
    k+l = (i+(dvSlot k i+1))+l := congrArg (·+l) (dvSlot_add_eq hi)
    _ = (l+dvSlot k i)+(i+1) := by ac_rfl

theorem dvSlot_append_tail (i k l : M) : dvSlot (k+l) (k+i) = dvSlot l i := by
  unfold dvSlot
  rw [add_assoc,add_tsub_add_eq_tsub_left]

noncomputable def projectBound (o off old u : M) : M :=
  termValVec u old (embeddingVector o off old old)

def CoversSlot (o off old : M) : Prop := ∀ j < old, ∃ i < len o, slot o.[i] = off+j

theorem projectBound_len {o off old u : M} (h : CoversSlot o off old) :
    len (projectBound o off old u) = old := by
  exact len_termValVec (by simpa using (embeddingVector_wellFormed (n := 0) h).isUTerm)

theorem projectBound_nth_outer {o off old u j : M} (h : CoversSlot o off old) (hj : j < old) :
    (projectBound o off old u).[dvSlot old j] = u.[dvSlot (len o) (position o (off+j))] := by
  have hV : IsUTermVec ℒₒᵣ old (embeddingVector o off old old) := by
    simpa using (embeddingVector_wellFormed (n := 0) h).isUTerm
  have hi := dvSlot_lt hj
  unfold projectBound
  rw [nth_termValVec hV hi,embeddingVector_nth _ _ _ _ _ hi,termVal_bvar,image,ite_eq_left hi]
  change u.[dvSlot (len o) (position o (off+dvSlot old (dvSlot old j)))] = _
  rw [dvSlot_invol hj]

theorem project_environment {o off old u e : M} (h : CoversSlot o off old)
    (hu : len u = len o) :
    termValVec (append u e) (old+len e) (embeddingVector o off old (old+len e)) =
      append (projectBound o off old u) e := by
  let w := embeddingVector o off old (old+len e)
  let w₀ := embeddingVector o off old old
  have hW : IsUTermVec ℒₒᵣ (old+len e) w := (embeddingVector_wellFormed (n := len e) h).isUTerm
  have hW₀ : IsUTermVec ℒₒᵣ old w₀ := by
    simpa only [add_zero] using (embeddingVector_wellFormed (n := 0) h).isUTerm
  have hL : len (projectBound o off old u) = old := projectBound_len h
  change termValVec (append u e) (old+len e) w = _
  apply nth_ext' (old+len e) (len_termValVec hW) (by rw [append_len,hL])
  intro i hi
  rw [nth_termValVec hW hi]
  change termVal (append u e) (embeddingVector o off old (old+len e)).[i] = _
  rw [embeddingVector_nth _ _ _ _ _ hi,termVal_bvar]
  by_cases hilt : i < old
  · have himg := (image_bound_slot h hilt).1
    rw [append_nth_new _ _ _ (hu.symm ▸ himg),
      append_nth_new _ _ _ (hL.symm ▸ hilt)]
    unfold projectBound
    rw [nth_termValVec hW₀ hilt,embeddingVector_nth _ _ _ _ _ hilt,termVal_bvar]
  · have he : i = old+(i-old) := by rw [add_comm,tsub_add_cancel_of_le (le_of_not_gt hilt)]
    rw [image,ite_eq_right hilt,←hu,append_nth_old]
    have hh := append_nth_old (projectBound o off old u) e (i-old)
    rw [hL,←he] at hh
    exact hh.symm

noncomputable def projectLeft (v w u : M) : M :=
  projectBound (schedule v w) 0 (len v) u

noncomputable def projectRight (v w u : M) : M :=
  projectBound (schedule v w) (len v) (len w) u

theorem schedule_covers_left (v w : M) : CoversSlot (schedule v w) 0 (len v) := by
  intro j hj
  obtain ⟨i,hi,he⟩ := (schedule_covers v w).1 j hj
  exact ⟨i,hi,by simp [he]⟩

theorem schedule_covers_right (v w : M) : CoversSlot (schedule v w) (len v) (len w) := by
  intro j hj
  obtain ⟨i,hi,he⟩ := (schedule_covers v w).2 j hj
  exact ⟨i,hi,by simp [he]⟩

theorem merge_left_matrix_readout {v w u e p : M}
    (hu : len u = len v+len w) (hp : IsSemiformula ℒₒᵣ (len v+len e) p)
    (hb : IsBounded p) :
    BoundedSatisfied (append u e) (leftBody v w (len e) p) ↔
      BoundedSatisfied (append (projectLeft v w u) e) p := by
  have h := leftMatrix_disquotation v w (len e) (append u e) p hp hb
  dsimp only at h
  unfold leftBody projectLeft
  rw [h,project_environment (schedule_covers_left v w) (by rwa [schedule_len])]

theorem merge_right_matrix_readout {v w u e p : M}
    (hu : len u = len v+len w) (hp : IsSemiformula ℒₒᵣ (len w+len e) p)
    (hb : IsBounded p) :
    BoundedSatisfied (append u e) (rightBody v w (len e) p) ↔
      BoundedSatisfied (append (projectRight v w u) e) p := by
  have h := rightMatrix_disquotation v w (len e) (append u e) p hp hb
  dsimp only at h
  unfold rightBody projectRight
  rw [h,project_environment (schedule_covers_right v w) (by rwa [schedule_len])]

end TruthLib.RigidityArithmeticUpper.SatBlock
