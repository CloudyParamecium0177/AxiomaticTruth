import TruthLib.RigidityArithmeticUpperNormalizerData

/-! Exact rank and typing of the native normalization state operations. -/
namespace TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def View (n a : M) : Prop :=
  Bits (π₁ a) ∧ IsBounded (π₂ a) ∧ IsSemiformula ℒₒᵣ (n+len (π₁ a)) (π₂ a)

def SigFirst (a : M) : Prop := (π₁ a).[0] = 0

def PiFirst (a : M) : Prop := π₁ a = 0 ∨ (π₁ a).[0] = 1

noncomputable def viewCode (a : M) : M := wrap (π₁ a) (π₂ a)

theorem viewCode_wellFormed {n a : M} (h : View n a) :
    IsSemiformula ℒₒᵣ n (viewCode a) :=
  (wrap_semiformula _ _ _).mpr h.2.2

theorem dual_view {n a : M} (h : View n a) : View n (dual a) := by
  simp only [View,dual,dualData,pi₁_pair,pi₂_pair,flip_len] at *
  exact ⟨flip_bits _,IsBounded.neg h.2.2.isUFormula h.2.1,h.2.2.neg⟩

theorem dual_SigFirst {a : M} (h : PiFirst a) : SigFirst (dual a) := by
  rcases h with h | h
  · simp [SigFirst,dual,dualData,h]
  · have hv : π₁ a ≠ 0 := by intro e; simp [e] at h
    have hl : 0 < len (π₁ a : M) := pos_iff_ne_zero.mpr (not_congr len_zero_iff_eq_nil |>.mpr hv)
    simp [SigFirst,dual,dualData,flip_nth hl,h,flipBit]

theorem dual_PiFirst {a : M} (h : SigFirst a) : PiFirst (dual a) := by
  change (π₁ a).[0] = 0 at h
  by_cases hv : π₁ a = 0
  · simp [PiFirst,dual,dualData,hv]
  · have hl : 0 < len (π₁ a : M) := pos_iff_ne_zero.mpr (not_congr len_zero_iff_eq_nil |>.mpr hv)
    exact Or.inr (by simp [dual,dualData,flip_nth hl,h,flipBit])

theorem flip_flip {v : M} (h : Bits v) : flip (flip v) = v := by
  apply nth_ext (by simp [flip_len])
  intro j hj
  have hj' : j < len v := by simpa only [flip_len] using hj
  rw [flip_nth (by simpa only [flip_len] using hj'),flip_nth hj']
  rcases h j hj' with he | he <;> simp [he,flipBit]

theorem dual_sigmaRank {a : M} (h : Bits (π₁ a)) :
    sigmaRank (π₁ (dual a)) = piRank (π₁ a) := by
  simpa [dual,dualData] using sigmaRank_flip h

theorem dual_piRank {a : M} (h : Bits (π₁ a)) :
    piRank (π₁ (dual a)) = sigmaRank (π₁ a) := by
  simpa only [dual,dualData,pi₁_pair,flip_flip h] using (sigmaRank_flip (flip_bits (π₁ a))).symm

theorem sigJoin_view (d : Bool) {n a b : M} (ha : View n a) (hb : View n b) :
    View n (sigJoin d n a b) := by
  let v := π₁ a
  let w := π₁ b
  let p := π₂ a
  let q := π₂ b
  have hwp : IsSemiformula ℒₒᵣ (len v+n) p := by simpa [v,p,add_comm n] using ha.2.2
  have hwq : IsSemiformula ℒₒᵣ (len w+n) q := by simpa [w,q,add_comm n] using hb.2.2
  have hl := leftMatrix_slots (π₁ a) (π₁ b) n
  have hr := rightMatrix_slots (π₁ a) (π₁ b) n
  have hFormL := hwp.subst hl
  have hFormR := hwq.subst hr
  have hBndL := ha.2.1.subst hl hwp
  have hBndR := hb.2.1.subst hr hwq
  refine ⟨?_,?_,?_⟩
  · simpa [sigJoin,joinData] using schedule_tags_bits (π₁ a) (π₁ b) ha.1 hb.1
  · simp only [sigJoin,joinData,pi₂_pair]
    cases d
    · exact IsBounded.or_iff.mpr ⟨hBndL,hBndR⟩
    · exact IsBounded.and_iff.mpr ⟨hBndL,hBndR⟩
  · simp only [sigJoin,joinData,pi₁_pair,pi₂_pair,tags_len,schedule_len]
    rw [show n+(len (π₁ a)+len (π₁ b)) = len (π₁ a)+len (π₁ b)+n by ac_rfl]
    cases d
    · exact IsSemiformula.or.mpr ⟨hFormL,hFormR⟩
    · exact IsSemiformula.and.mpr ⟨hFormL,hFormR⟩

theorem sigJoin_SigFirst (d : Bool) {n a b : M} (ha : SigFirst a) (hb : SigFirst b) :
    SigFirst (sigJoin d n a b) := by
  simp only [SigFirst,sigJoin,joinData,pi₁_pair] at *
  let v := π₁ a
  let w := π₁ b
  change (tags (schedule v w)).[0] = 0
  by_cases hl : (0:M) < len v+len w
  · rw [tags_nth (by simpa only [schedule_len] using hl)]
    rcases stage_next v w 0 hl with ⟨_,_,_,h⟩ | ⟨_,_,_,h⟩
    · rw [h,tag_entry,stage_zero,left_state]; exact ha
    · rw [h,tag_entry,stage_zero,right_state]; exact hb
  · apply nth_lt_len
    rw [tags_len,schedule_len]
    exact le_of_not_gt hl

theorem sigJoin_rank (d : Bool) {n a b c : M} (ha : View n a) (hb : View n b)
    (hA : SigFirst a) (hB : SigFirst b) (ha' : sigmaRank (π₁ a) ≤ c) (hb' : sigmaRank (π₁ b) ≤ c) :
    sigmaRank (π₁ (sigJoin d n a b)) ≤ c := by
  simp only [sigJoin,joinData,pi₁_pair]
  change (π₁ a).[0] = 0 at hA
  change (π₁ b).[0] = 0 at hB
  exact (schedule_rank (π₁ a) (π₁ b) ha.1 hb.1 hA hB).trans
    (max_le (by simpa [sigmaRank,hA] using ha') (by simpa [sigmaRank,hB] using hb'))

theorem piJoin_view (d : Bool) {n a b : M} (ha : View n a) (hb : View n b) :
    View n (piJoin d n a b) := dual_view (sigJoin_view (!d) (dual_view ha) (dual_view hb))

theorem piJoin_PiFirst (d : Bool) {n a b : M} (ha : PiFirst a) (hb : PiFirst b) :
    PiFirst (piJoin d n a b) := dual_PiFirst (sigJoin_SigFirst (!d) (dual_SigFirst ha) (dual_SigFirst hb))

theorem piJoin_rank (d : Bool) {n a b c : M} (ha : View n a) (hb : View n b)
    (hA : PiFirst a) (hB : PiFirst b) (ha' : piRank (π₁ a) ≤ c) (hb' : piRank (π₁ b) ≤ c) :
    piRank (π₁ (piJoin d n a b)) ≤ c := by
  unfold piJoin
  rw [dual_piRank (sigJoin_view (!d) (dual_view ha) (dual_view hb)).1]
  exact sigJoin_rank (!d) (dual_view ha) (dual_view hb) (dual_SigFirst hA) (dual_SigFirst hB)
    (by simpa only [dual_sigmaRank ha.1]) (by simpa only [dual_sigmaRank hb.1])

end TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
