import TruthLib.RigidityArithmeticUpperSatProofMergeEnds
import TruthLib.RigidityArithmeticUpperSatProofMergeClose

/-! Actual native backwards proof inference at a selected step of
the pinned arithmetic merge schedule. The input is an accepted PA
proof at the immediately next frontier, not a semantic equivalence. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 750000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def frontierForm (v j i x p : M) : M :=
  wrap (suffix v j) (frontierMatrix x i p)

noncomputable def frontierBoolCode (d : Bool) (p q : M) : M := if d then p ^⋏ q else p ^⋎ q

theorem frontierBoolCode_typed_val (d : Bool) (P Q : Formula M ℒₒᵣ) :
    (mergeTypedBool d P Q).val = frontierBoolCode d P.val Q.val := by
  cases d <;> rfl

theorem frontierForm_typed {pos : M→M→M} {o off v j i x p n : M}
    (hx : FrontierVec pos o off (len v) j i n x) (hp : IsSemiformula ℒₒᵣ (len v+n) p) :
    IsSemiformula ℒₒᵣ 0 (frontierForm v j i x p) := by
  apply (wrap_semiformula (suffix v j) _ 0).mpr
  rw [zero_add,suffix_len]
  exact (shiftBy_semiformula hp i).subst hx.typed

theorem frontierForm_child_typed {pos : M→M→M} {o off v j i x p n : M}
    (hx : FrontierVec pos o off (len v) j i n x) (hp : IsSemiformula ℒₒᵣ (len v+n) p)
    (hj : j < len v) : IsSemiformula ℒₒᵣ 1 (frontierForm v (j+1) i x p) := by
  apply (wrap_semiformula (suffix v (j+1)) _ 1).mpr
  rw [suffix_len,add_comm]
  have he : len v-(j+1)+1 = len v-j := by
    simpa using Arithmetic.sub_succ_add_succ hj (0:M)
  rw [he]
  exact (shiftBy_semiformula hp i).subst hx.typed

theorem frontierForm_head (v j i x p : M) (hj : j<len v) :
    frontierForm v j i x p =
      (if v.[j]=0 then ^∃ frontierForm v (j+1) i x p else ^∀ frontierForm v (j+1) i x p) := by
  unfold frontierForm
  rw [suffix_expose_head hj,wrap_adjoin]

private theorem frontierForm_new_whole {v w i n z z' m : M}
    (hi : i < len v+len w)
    (hz : FrontierVec frontierGlobalPosition (schedule v w) 0 (len v+len w) i i n z)
    (hz' : FrontierVec frontierGlobalPosition (schedule v w) 0 (len v+len w) (i+1) (i+1) n z')
    (hm : IsSemiformula ℒₒᵣ (len v+len w+n) m) :
    free ℒₒᵣ (frontierForm (tags (schedule v w)) (i+1) i z m) =
      frontierForm (tags (schedule v w)) (i+1) (i+1) z' m := by
  have ho : len (tags (schedule v w)) = len v+len w := by rw [tags_len,schedule_len]
  unfold frontierForm
  apply free_frontier_suffix_selected hz hz' hm hi (by rw [suffix_len,ho]) (by simp [frontierGlobalPosition])
  intro j h hj
  have hjPlus := lt_iff_succ_le.mp hj
  simp only [frontierGlobalPosition, zero_add]
  apply (Arithmetic.tsub_lt_iff_left hjPlus).mpr
  have he : (len v+len w)-i+i = len v+len w := tsub_add_cancel_of_le hi.le
  have hle := add_le_add_right h i
  rw [add_comm i (_-i),he] at hle
  exact hle.trans_lt (add_lt_add_right (lt_add_one j) i)

-- The two sides retain their own pending arities.  The merged side
-- uses the exact scheduled tags and the single shared frontier.
noncomputable def frontierConclusion (d : Bool) (v w i p q m x y z : M) : M :=
  iff ℒₒᵣ (frontierBoolCode d
    (frontierForm v (left (stage v w i)) i x p)
    (frontierForm w (right (stage v w i)) i y q))
    (frontierForm (tags (schedule v w)) i i z m)

theorem provable_frontier_step_left {d : Bool} {v w i n p q m x y z x' y' z' : M}
    (hi : i<len v+len w)
    (hL : left (stage v w i)<len v)
    (hL' : left (stage v w (i+1))=left (stage v w i)+1)
    (hR' : right (stage v w (i+1))=right (stage v w i))
    (he : (schedule v w).[i] = entry (left (stage v w i)) v.[left (stage v w i)])
    (hp : IsSemiformula ℒₒᵣ (len v+n) p) (hq : IsSemiformula ℒₒᵣ (len w+n) q)
    (hm : IsSemiformula ℒₒᵣ (len v+len w+n) m)
    (hx : FrontierVec position (schedule v w) 0 (len v) (left (stage v w i)) i n x)
    (hy : FrontierVec position (schedule v w) (len v) (len w) (right (stage v w i)) i n y)
    (hz : FrontierVec frontierGlobalPosition (schedule v w) 0 (len v+len w) i i n z)
    (hx' : FrontierVec position (schedule v w) 0 (len v) (left (stage v w (i+1))) (i+1) n x')
    (hy' : FrontierVec position (schedule v w) (len v) (len w) (right (stage v w (i+1))) (i+1) n y')
    (hz' : FrontierVec frontierGlobalPosition (schedule v w) 0 (len v+len w) (i+1) (i+1) n z')
    (h : Provable (𝗣𝗔 : ArithmeticTheory) (frontierConclusion d v w (i+1) p q m x' y' z')) :
    Provable (𝗣𝗔 : ArithmeticTheory) (frontierConclusion d v w i p q m x y z) := by
  let l := left (stage v w i)
  let r := right (stage v w i)
  let o := tags (schedule v w)
  have ho : len o = len v+len w := by simp [o,tags_len,schedule_len]
  let b := v.[l]
  have ht : o.[i]=b := by
    change (tags (schedule v w)).[i] = v.[l]
    rw [tags_nth (by rwa [schedule_len]),he,tag_entry]
  let P : Bootstrapping.Semiformula M ℒₒᵣ 1 :=
    ⟨frontierForm v (l+1) i x p,by simpa [l] using frontierForm_child_typed hx hp hL⟩
  let C : Formula M ℒₒᵣ := ⟨frontierForm w r i y q,frontierForm_typed hy hq⟩
  let Q : Bootstrapping.Semiformula M ℒₒᵣ 1 :=
    ⟨frontierForm o (i+1) i z m,by
      have hzt : FrontierVec frontierGlobalPosition (schedule v w) 0 (len o) i i n z := by rwa [ho]
      have hmt : IsSemiformula ℒₒᵣ (len o+n) m := by rwa [ho]
      simpa using frontierForm_child_typed (v:=o) hzt hmt (by rwa [ho])⟩
  have hP : P.free.val = frontierForm v (l+1) (i+1) x' p := by
    change free ℒₒᵣ (frontierForm v (l+1) i x p) = _
    rw [hL'] at hx'
    exact free_frontier_suffix_selected hx hx' hp hL (suffix_len v (l+1))
      (by simpa using left_frontier_selected_position hi he)
      (fun _ a b => frontier_left_old_position hi.le a b)
  have hC : C.shift.val = frontierForm w r (i+1) y' q := by
    change shift ℒₒᵣ (frontierForm w r i y q) = _
    rw [hR'] at hy'
    exact shift_frontier_suffix_unselected hy hy' hq (suffix_len w r)
      (fun _ a b => frontier_right_old_position hi.le a b)
  have hQ : Q.free.val = frontierForm o (i+1) (i+1) z' m := by
    exact frontierForm_new_whole hi hz hz' hm
  have hObj : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ mergeTypedBool d P.free C.shift 🡘 Q.free := by
    apply tprovable_iff_provable.mpr
    rw [Bootstrapping.Semiformula.val_iff,frontierBoolCode_typed_val,hP,hC,hQ]
    simpa only [frontierConclusion,hL',hR',l,r,o] using h
  have hP0 : (mergeTypedQuant b P).val = frontierForm v l i x p := by
    rw [frontierForm_head v l i x p hL]
    by_cases h : b=0 <;> simp [mergeTypedQuant,h,b,P]
  have hQ0 : (mergeTypedQuant b Q).val = frontierForm o i i z m := by
    rw [frontierForm_head o i i z m (by rwa [ho]),ht]
    by_cases h : b=0 <;> simp [mergeTypedQuant,h,Q]
  have h0 := tprovable_iff_provable.mp (tprovable_merge_frontier_close_left d b C P Q hObj)
  rw [Bootstrapping.Semiformula.val_iff,frontierBoolCode_typed_val,hP0,hQ0] at h0
  exact h0

theorem provable_frontier_step_right {d : Bool} {v w i n p q m x y z x' y' z' : M}
    (hi : i<len v+len w)
    (hR : right (stage v w i)<len w)
    (hL' : left (stage v w (i+1))=left (stage v w i))
    (hR' : right (stage v w (i+1))=right (stage v w i)+1)
    (he : (schedule v w).[i] = entry (len v+right (stage v w i)) w.[right (stage v w i)])
    (hp : IsSemiformula ℒₒᵣ (len v+n) p) (hq : IsSemiformula ℒₒᵣ (len w+n) q)
    (hm : IsSemiformula ℒₒᵣ (len v+len w+n) m)
    (hx : FrontierVec position (schedule v w) 0 (len v) (left (stage v w i)) i n x)
    (hy : FrontierVec position (schedule v w) (len v) (len w) (right (stage v w i)) i n y)
    (hz : FrontierVec frontierGlobalPosition (schedule v w) 0 (len v+len w) i i n z)
    (hx' : FrontierVec position (schedule v w) 0 (len v) (left (stage v w (i+1))) (i+1) n x')
    (hy' : FrontierVec position (schedule v w) (len v) (len w) (right (stage v w (i+1))) (i+1) n y')
    (hz' : FrontierVec frontierGlobalPosition (schedule v w) 0 (len v+len w) (i+1) (i+1) n z')
    (h : Provable (𝗣𝗔 : ArithmeticTheory) (frontierConclusion d v w (i+1) p q m x' y' z')) :
    Provable (𝗣𝗔 : ArithmeticTheory) (frontierConclusion d v w i p q m x y z) := by
  let l := left (stage v w i)
  let r := right (stage v w i)
  let o := tags (schedule v w)
  have ho : len o = len v+len w := by simp [o,tags_len,schedule_len]
  let b := w.[r]
  have ht : o.[i]=b := by
    change (tags (schedule v w)).[i] = w.[r]
    rw [tags_nth (by rwa [schedule_len]),he,tag_entry]
  let P : Bootstrapping.Semiformula M ℒₒᵣ 1 :=
    ⟨frontierForm w (r+1) i y q,by simpa [r] using frontierForm_child_typed hy hq hR⟩
  let C : Formula M ℒₒᵣ := ⟨frontierForm v l i x p,frontierForm_typed hx hp⟩
  let Q : Bootstrapping.Semiformula M ℒₒᵣ 1 :=
    ⟨frontierForm o (i+1) i z m,by
      have hzt : FrontierVec frontierGlobalPosition (schedule v w) 0 (len o) i i n z := by rwa [ho]
      have hmt : IsSemiformula ℒₒᵣ (len o+n) m := by rwa [ho]
      simpa using frontierForm_child_typed (v:=o) hzt hmt (by rwa [ho])⟩
  have hP : P.free.val = frontierForm w (r+1) (i+1) y' q := by
    change free ℒₒᵣ (frontierForm w (r+1) i y q) = _
    rw [hR'] at hy'
    exact free_frontier_suffix_selected hy hy' hq hR (suffix_len w (r+1))
      (right_frontier_selected_position hi he)
      (fun _ a b => frontier_right_old_position hi.le a b)
  have hC : C.shift.val = frontierForm v l (i+1) x' p := by
    change shift ℒₒᵣ (frontierForm v l i x p) = _
    rw [hL'] at hx'
    exact shift_frontier_suffix_unselected hx hx' hp (suffix_len v l)
      (fun _ a b => frontier_left_old_position hi.le a b)
  have hQ : Q.free.val = frontierForm o (i+1) (i+1) z' m := by
    exact frontierForm_new_whole hi hz hz' hm
  have hObj : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ mergeTypedBool d C.shift P.free 🡘 Q.free := by
    apply tprovable_iff_provable.mpr
    rw [Bootstrapping.Semiformula.val_iff,frontierBoolCode_typed_val,hP,hC,hQ]
    simpa only [frontierConclusion,hL',hR',l,r,o] using h
  have hP0 : (mergeTypedQuant b P).val = frontierForm w r i y q := by
    rw [frontierForm_head w r i y q hR]
    by_cases h : b=0 <;> simp [mergeTypedQuant,h,b,P]
  have hQ0 : (mergeTypedQuant b Q).val = frontierForm o i i z m := by
    rw [frontierForm_head o i i z m (by rwa [ho]),ht]
    by_cases h : b=0 <;> simp [mergeTypedQuant,h,Q]
  have h0 := tprovable_iff_provable.mp (tprovable_merge_frontier_close_right d b C P Q hObj)
  rw [Bootstrapping.Semiformula.val_iff,frontierBoolCode_typed_val,hP0,hQ0] at h0
  exact h0

end TruthLib.RigidityArithmeticUpper.SatBlock
