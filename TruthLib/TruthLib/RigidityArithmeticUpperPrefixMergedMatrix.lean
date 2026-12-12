import TruthLib.RigidityArithmeticUpperPrefixMergeRank
import TruthLib.RigidityArithmeticUpperPrefixSlots
import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Hierarchy

/-! Complete syntactic blockwise merge of two already-prenex native
formulas, at arbitrary internal rank. Separate full satisfaction
correctness for the interleaved quantifier game is required. -/
namespace TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def leftBody (v w n p : M) : M :=
  subst ℒₒᵣ (embeddingVector (schedule v w) 0 (len v) (len v+n)) p

noncomputable def rightBody (v w n q : M) : M :=
  subst ℒₒᵣ (embeddingVector (schedule v w) (len v) (len w) (len w+n)) q

noncomputable def mergedOr (v w n p q : M) : M :=
  wrap (tags (schedule v w)) (leftBody v w n p ^⋎ rightBody v w n q)

noncomputable def mergedAnd (v w n p q : M) : M :=
  wrap (tags (schedule v w)) (leftBody v w n p ^⋏ rightBody v w n q)

theorem schedule_tags_bits (v w : M) (hv : Bits v) (hw : Bits w) :
    Bits (tags (schedule v w)) := by
  intro i hi
  rw [tags_len] at hi
  rw [tags_nth hi]
  obtain hg := stage_goodEntries v w (len v+len w) (le_refl _)
  change i < len (output (stage v w (len v+len w))) at hi
  rcases hg i hi with ⟨a,_,ha,h⟩ | ⟨a,_,ha,h⟩
  · change tag (output (stage v w (len v+len w))).[i] = 0 ∨ tag (output (stage v w (len v+len w))).[i] = 1
    rw [h,tag_entry]
    exact hv a ha
  · change tag (output (stage v w (len v+len w))).[i] = 0 ∨ tag (output (stage v w (len v+len w))).[i] = 1
    rw [h,tag_entry]
    exact hw a ha

theorem mergedOr_below (v w c n p q : M)
    (hv : Bits v) (hw : Bits w) (hV : v.[0] = 0) (hW : w.[0] = 0)
    (hcv : blocks v ≤ c) (hcw : blocks w ≤ c)
    (hp : IsSemiformula ℒₒᵣ (len v+n) p) (hq : IsSemiformula ℒₒᵣ (len w+n) q)
    (hbp : IsBounded p) (hbq : IsBounded q) :
    PrenexBelow c n (mergedOr v w n p q) := by
  have hl := leftMatrix_slots v w n
  have hr := rightMatrix_slots v w n
  have hf := hp.subst hl
  have hg := hq.subst hr
  refine ⟨tags (schedule v w),_,schedule_tags_bits v w hv hw,?_,?_,rfl,
    (schedule_rank v w hv hw hV hW).trans (max_le hcv hcw)⟩
  · exact IsBounded.or_iff.mpr ⟨hbp.subst hl hp,hbq.subst hr hq⟩
  · rw [tags_len,schedule_len,show n + (len v + len w) = len v+len w+n by ac_rfl]
    exact IsSemiformula.or.mpr ⟨hf,hg⟩

theorem mergedAnd_below (v w c n p q : M)
    (hv : Bits v) (hw : Bits w) (hV : v.[0] = 0) (hW : w.[0] = 0)
    (hcv : blocks v ≤ c) (hcw : blocks w ≤ c)
    (hp : IsSemiformula ℒₒᵣ (len v+n) p) (hq : IsSemiformula ℒₒᵣ (len w+n) q)
    (hbp : IsBounded p) (hbq : IsBounded q) :
    PrenexBelow c n (mergedAnd v w n p q) := by
  have hl := leftMatrix_slots v w n
  have hr := rightMatrix_slots v w n
  have hf := hp.subst hl
  have hg := hq.subst hr
  refine ⟨tags (schedule v w),_,schedule_tags_bits v w hv hw,?_,?_,rfl,
    (schedule_rank v w hv hw hV hW).trans (max_le hcv hcw)⟩
  · exact IsBounded.and_iff.mpr ⟨hbp.subst hl hp,hbq.subst hr hq⟩
  · rw [tags_len,schedule_len,show n + (len v + len w) = len v+len w+n by ac_rfl]
    exact IsSemiformula.and.mpr ⟨hf,hg⟩

end TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
