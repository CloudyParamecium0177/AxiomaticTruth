import TruthLib.RigidityArithmeticUpperSatProofLiteralOne
import TruthLib.RigidityArithmeticUpperSatProofMergeNative

/-! Preservation of the absence of free names through the actual mixed-prefix compiler operations. The final two equalities identify the homogeneous existential case at internally arbitrary lengths. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 550000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def NativeClosedView (n a : M) : Prop :=
  (ℒₒᵣ).IsSemisentence (n + len (π₁ a)) (π₂ a)

theorem NativeClosedView.wrapped {n a : M} (ha : NativeClosedView n a) :
    (ℒₒᵣ).IsSemisentence n (viewCode a) := by
  unfold NativeClosedView at ha
  refine Language.IsSemisentence.of_shift_eq ((wrap_semiformula _ _ _).mpr ha.isSemiformula) ?_
  rw [viewCode,wrap_old_shift _ _ n ha.isSemiformula,ha.shift_eq]

theorem NativeClosedView.dualized {n a : M} (ha : NativeClosedView n a) :
    NativeClosedView n (dual a) := by
  simpa only [NativeClosedView,dual,dualData,pi₁_pair,pi₂_pair,flip_len,
    Language.IsSemisentence.neg_iff] using ha

theorem NativeClosedView.prepended {n a : M} (ha : NativeClosedView (n+1) a) (b : M) :
    NativeClosedView n (prepend b a) := by
  simp only [NativeClosedView,prepend,pi₁_pair,pi₂_pair,len_adjoin] at *
  rwa [show n+(len (π₁ a)+1)=n+1+len (π₁ a) by ac_rfl]

theorem termShiftVec_embedding {o off old l k : M}
    (h : IsSemitermVec ℒₒᵣ l k (embeddingVector o off old l)) :
    termShiftVec ℒₒᵣ l (embeddingVector o off old l) = embeddingVector o off old l := by
  apply nth_ext' l (by simp [h.isUTerm]) (by simp)
  intro i hi
  rw [nth_termShiftVec h.isUTerm hi,embeddingVector_nth _ _ _ _ _ hi,termShift_bvar]

theorem NativeClosedView.joined {n a b : M} (ha : NativeClosedView n a)
    (hb : NativeClosedView n b) (d : Bool) : NativeClosedView n (sigJoin d n a b) := by
  unfold NativeClosedView at ha hb
  rw [add_comm n] at ha hb
  have hl := leftMatrix_slots (π₁ a) (π₁ b) n
  have hr := rightMatrix_slots (π₁ a) (π₁ b) n
  have hL := ha.subst hl (termShiftVec_embedding hl)
  have hR := hb.subst hr (termShiftVec_embedding hr)
  simp only [NativeClosedView,sigJoin,joinData,pi₁_pair,pi₂_pair,tags_len,schedule_len]
  rw [add_comm n]
  cases d
  · exact Language.IsSemisentence.or_iff.mpr ⟨hL,hR⟩
  · exact Language.IsSemisentence.and_iff.mpr ⟨hL,hR⟩

theorem NativeClosedView.piJoined {n a b : M} (ha : NativeClosedView n a)
    (hb : NativeClosedView n b) (d : Bool) : NativeClosedView n (piJoin d n a b) :=
  (ha.dualized.joined hb.dualized (!d)).dualized

theorem NativeClosedView.canonical {n a : M} (ha : NativeClosedView n a) :
    NativeClosedView n (canon n a) := by
  have ht : NativeClosedView n ⟪dummy M,(^⊤:M)⟫ := by
    simp [NativeClosedView]
  simpa only [sigJoin,pi₁_pair,pi₂_pair,canon,canonData] using ht.joined ha true

theorem wrap_repeat_existential (k p : M) : wrap (repeatVec 0 k) p = qqExss p k := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih => simp [repeatVec_succ,ih,qqExss_succ]

theorem tags_schedule_repeat_zero (k l : M) :
    tags (schedule (repeatVec 0 k) (repeatVec 0 l)) = repeatVec 0 (k+l) := by
  let v := repeatVec (0:M) k
  let w := repeatVec (0:M) l
  apply nth_ext (by simp [tags_len,schedule_len])
  intro i hi
  rw [tags_len] at hi
  rw [tags_nth hi,nth_repeatVec _ _ (by simpa [schedule_len] using hi)]
  have hg := stage_goodEntries v w (len v+len w) le_rfl
  change i < len (output (stage v w (len v+len w))) at hi
  change tag (output (stage v w (len v+len w))).[i] = 0
  rcases hg i hi with ⟨j,_,hj,h⟩ | ⟨j,_,hj,h⟩
  · rw [h,tag_entry]
    exact nth_repeatVec _ _ (by simpa [v] using hj)
  · rw [h,tag_entry]
    exact nth_repeatVec _ _ (by simpa [w] using hj)

end TruthLib.RigidityArithmeticUpper.SatBlock
