import TruthLib.RigidityArithmeticUpperPrefixMergeAgreement
import TruthLib.RigidityArithmeticUpperPrefixMergedMatrix
import AlphaCentauri.Bootstrapping.HenkinSatisfaction

/-! Exact closure of the three coded assignments at the end of the
interleaving. The bridge is literal substitution identity, not an
assumption about truth of bounded formulas. -/
namespace TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem reverse_twice {k a : M} (ha : a < k) :
    k-(k-(a+1)+1) = a := by
  have he : (k-(a+1)+1)+a = k := by
    rw [add_assoc,add_comm 1 a,Arithmetic.sub_add_self_of_le (lt_iff_succ_le.mp ha)]
  calc
    _ = ((k-(a+1)+1)+a)-(k-(a+1)+1) := by rw [he]
    _ = _ := by simp

private theorem reverse_lt {k a : M} (ha : a < k) : k-(a+1) < k := by
  have e : k-(a+1)+1 = k-a := by simpa using (Arithmetic.sub_succ_add_succ ha (0:M))
  exact lt_of_lt_of_le (lt_add_one _) (e ▸ Arithmetic.sub_le_self k a)

theorem agree_final_left {v w n s l r : M} (h : Agree v w n (len v+len w) s l r)
    {a : M} (ha : a < len v+n) :
    (dec s).[image (schedule v w) 0 (len v) a] = (dec l).[a] := by
  have hz := stage_final_indices v w
  simp only [Agree,hz.1,hz.2] at h
  by_cases hh : a < len v
  · have hd : len v-(a+1) < len v := reverse_lt hh
    have e := h.2.1 _ hd
    rw [reverse_twice hh] at e
    simpa [image,hh,schedule_len] using e.symm
  · have hv : len v ≤ a := le_of_not_gt hh
    have hd : a-len v < n := by
      apply lt_of_add_lt_add_left (a := len v)
      rwa [add_comm (len v),Arithmetic.sub_add_self_of_le hv]
    have e := (h.1 _ hd).1
    rw [add_comm (len v),Arithmetic.sub_add_self_of_le hv] at e
    simpa [image,hh,schedule_len] using e.symm

theorem agree_final_right {v w n s l r : M} (h : Agree v w n (len v+len w) s l r)
    {a : M} (ha : a < len w+n) :
    (dec s).[image (schedule v w) (len v) (len w) a] = (dec r).[a] := by
  have hz := stage_final_indices v w
  simp only [Agree,hz.1,hz.2] at h
  by_cases hh : a < len w
  · have hd : len w-(a+1) < len w := reverse_lt hh
    have e := h.2.2 _ hd
    rw [reverse_twice hh] at e
    simpa [image,hh,schedule_len] using e.symm
  · have hv : len w ≤ a := le_of_not_gt hh
    have hd : a-len w < n := by
      apply lt_of_add_lt_add_left (a := len w)
      rwa [add_comm (len w),Arithmetic.sub_add_self_of_le hv]
    have e := (h.1 _ hd).2
    rw [add_comm (len w),Arithmetic.sub_add_self_of_le hv] at e
    simpa [image,hh,schedule_len] using e.symm

private theorem embedded_subst_assignment {o off old n N s t p : M}
    (hp : IsSemiformula ℒₒᵣ (old+n) p)
    (hw : IsSemitermVec ℒₒᵣ (old+n) N (embeddingVector o off old (old+n)))
    (hvalue : ∀ a < old+n, (dec s).[image o off old a] = (dec t).[a]) :
    subst ℒₒᵣ (henkinFvarVec N s) (subst ℒₒᵣ (embeddingVector o off old (old+n)) p) =
      subst ℒₒᵣ (henkinFvarVec (old+n) t) p := by
  let W := embeddingVector o off old (old+n)
  let U := henkinFvarVec N s
  let V := henkinFvarVec (old+n) t
  have hu : IsSemitermVec ℒₒᵣ N 0 U := isSemitermVec_henkinFvarVec _ _ _
  have hv : IsSemitermVec ℒₒᵣ (old+n) 0 V := isSemitermVec_henkinFvarVec _ _ _
  rw [substs_substs hp hu hw]
  congr 1
  apply nth_ext
  · rw [len_termSubstVec hw.isUTerm,hv.lh]
  · intro a ha
    rw [len_termSubstVec hw.isUTerm] at ha
    have hidx : image o off old a < N := by simpa [embeddingVector_nth o off old (old+n) a ha] using hw.nth ha
    rw [nth_termSubstVec hw.isUTerm ha,embeddingVector_nth o off old (old+n) a ha,
      termSubst_bvar];
    dsimp only [U];
    rw [nth_henkinFvarVec _ _ _ hidx,nth_henkinFvarVec _ _ _ ha,hvalue a ha]

theorem leftBody_inst {v w n s l r p : M} (hp : IsSemiformula ℒₒᵣ (len v+n) p)
    (h : Agree v w n (len v+len w) s l r) :
    subst ℒₒᵣ (henkinFvarVec (len v+len w+n) s) (leftBody v w n p) =
      subst ℒₒᵣ (henkinFvarVec (len v+n) l) p :=
  embedded_subst_assignment hp (leftMatrix_slots v w n) (fun _ ha => agree_final_left h ha)

theorem rightBody_inst {v w n s l r q : M} (hq : IsSemiformula ℒₒᵣ (len w+n) q)
    (h : Agree v w n (len v+len w) s l r) :
    subst ℒₒᵣ (henkinFvarVec (len v+len w+n) s) (rightBody v w n q) =
      subst ℒₒᵣ (henkinFvarVec (len w+n) r) q :=
  embedded_subst_assignment hq (rightMatrix_slots v w n) (fun _ ha => agree_final_right h ha)

end TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
