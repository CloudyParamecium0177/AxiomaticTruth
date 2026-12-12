import TruthLib.EAFormulaTemplates
import TruthLib.EATypedPrefix

/-! Connect the F/G compiler to the parsed formula registry. The prefix
parser, not a user assertion about the machine, supplies disjoint child
spans and exact layout at each legal constructor. -/
namespace TruthLib.EATypedFormulaTemplates
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EATypedPrefix

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

noncomputable def logicalTag (s i : V) : V :=
  if tag s i = 5 then 0 else if tag s i = 6 then 1 else if tag s i = 7 then 2 else
  if tag s i = 8 then 3 else if tag s i = 9 then 4 else if tag s i = 10 then 5 else 6

noncomputable def span (s i : V) : V :=
  if endpoint s i = 0 then 0 else i+2-endpoint s i

private theorem span_def : LocallyDelta0Function₂ (span (V := V)) := by
  let i := LocallyDelta0Function.var (V := V) (1 : Fin 2)
  let e := endpoint_locallyDelta0 (V := V)
  have h := LocallyDelta0Function.ite (LocallyDelta0.eq e (.const 0)) (.const 0)
      (LocallyDelta0Function.sub.comp₂ (LocallyDelta0Function.add.comp₂ i (.const 2)) e)
  convert h using 2
  rfl

private theorem logicalTag_def : LocallyDelta0Function₂ (logicalTag (V := V)) := by
  let t := tag_locallyDelta0 (V := V)
  let c (n : V) := LocallyDelta0Function.const (V := V) (k := 2) n
  let test (n : V) := LocallyDelta0.eq t (c n)
  have h := LocallyDelta0Function.ite (test 5) (c 0) <|
    LocallyDelta0Function.ite (test 6) (c 1) <|
    LocallyDelta0Function.ite (test 7) (c 2) <|
    LocallyDelta0Function.ite (test 8) (c 3) <|
    LocallyDelta0Function.ite (test 9) (c 4) <|
    LocallyDelta0Function.ite (test 10) (c 5) (c 6)
  convert h using 2
  rfl

private theorem span_le (s i : V) : span s i ≤ i+1 := by
  unfold span
  split
  · exact zero_le
  · rename_i h
    have he : 1 ≤ endpoint s i := pos_iff_one_le.mp (pos_iff_ne_zero.mpr h)
    have he' : endpoint s i ≤ i+2 := (endpoint_le _ _).trans (by simp)
    apply lt_succ_iff_le.mp
    rw [add_assoc, one_add_one_eq_two]
    exact (Arithmetic.tsub_lt_iff_left he').mpr
      (lt_add_of_pos_right _ (pos_iff_ne_zero.mpr h))

noncomputable def skeleton : EAFormulaTemplates.Skeleton V where
  tag := logicalTag
  left := left
  right := right
  span := span
  tag_def := logicalTag_def
  left_def := left_locallyDelta0
  right_def := right_locallyDelta0
  span_def := span_def
  span_le := span_le

private theorem span_sum {s i : V} (h : 0 < endpoint s i) :
    span s i + endpoint s i = i+2 := by
  unfold span
  rw [ite_eq_right h.ne', sub_add_self_of_le ((endpoint_le _ _).trans (by simp))]

theorem goodLeaf {s i : V} (ht : tag s i = 5) (he : 0 < endpoint s i) :
    EAFormulaTemplates.GoodRow skeleton s i := by
  left
  refine ⟨?_, ?_⟩
  · change logicalTag s i = 0
    simp [logicalTag,ht]
  · change 1 ≤ span s i
    apply pos_iff_one_le.mp
    by_contra hz
    have hzero : span s i = 0 := le_antisymm (le_of_not_gt hz) zero_le
    have hh := span_sum he
    rw [hzero,zero_add] at hh
    exact (endpoint_le s i).not_gt (hh.symm ▸ (by simp : i+1 < i+2))

theorem goodUnary {s i : V} (ht : tag s i = 6 ∨ tag s i = 9 ∨ tag s i = 10)
    (ha : arity s i = 1) (hi : 0 < i) (he : 0 < endpoint s (left s i)) :
    EAFormulaTemplates.GoodRow skeleton s i := by
  right; left
  refine ⟨?_, left_lt (s := s) hi, ?_⟩
  · change logicalTag s i = 1 ∨ logicalTag s i = 4 ∨ logicalTag s i = 5
    rcases ht with ht | ht | ht <;> simp [logicalTag,ht]
  · change span s (left s i)+1 ≤ span s i
    have hr : endpoint s i = endpoint s (left s i) :=
      EAPrefixEndpoints.endpoint_unary arity arity_locallyDelta0 ha hi
    have ha := span_sum (hr.symm ▸ he)
    have hl := span_sum he
    rw [hr] at ha
    have hn : left s i + 1 = i := sub_add_self_of_le (pos_iff_one_le.mp hi)
    have hlast : span s (left s i)+1 + endpoint s (left s i) = i+2 := calc
      _ = (span s (left s i)+endpoint s (left s i))+1 := by ac_rfl
      _ = left s i+2+1 := by rw [hl]
      _ = (left s i+1)+2 := by ac_rfl
      _ = i+2 := by rw [hn]
    exact (add_right_cancel (hlast.trans ha.symm)).le

theorem goodBinary {s i : V} (ht : tag s i = 7 ∨ tag s i = 8)
    (ha : arity s i = 2) (hi : 0 < i) (hleft : 1 < endpoint s (left s i))
    (hright : 0 < endpoint s (right s i)) :
    EAFormulaTemplates.GoodRow skeleton s i := by
  right; right
  refine ⟨?_, left_lt (s := s) hi, right_lt hi hleft, ?_⟩
  · change logicalTag s i = 2 ∨ logicalTag s i = 3
    rcases ht with ht | ht <;> simp [logicalTag,ht]
  · change span s (left s i)+span s (right s i)+1 ≤ span s i
    have he : endpoint s i = endpoint s (right s i) :=
      EAPrefixEndpoints.endpoint_binary arity arity_locallyDelta0 ha hi hleft
    have hl := span_sum ((by simp : (0:V) < 1).trans hleft)
    have hr := span_sum hright
    have hp := span_sum (he.symm ▸ hright)
    rw [he] at hp
    have hn : left s i+1 = i := sub_add_self_of_le (pos_iff_one_le.mp hi)
    have h₂ : (2:V) ≤ endpoint s (left s i) := by
      rw [← one_add_one_eq_two]
      exact lt_iff_succ_le.mp hleft
    have hrightEq : right s i + 2 = endpoint s (left s i) := sub_add_self_of_le h₂
    have hh : span s (left s i)+span s (right s i)+1+endpoint s (right s i) = i+2 := calc
      _ = span s (left s i)+(span s (right s i)+endpoint s (right s i))+1 := by ac_rfl
      _ = span s (left s i)+endpoint s (left s i)+1 := by rw [hr,hrightEq]
      _ = left s i+2+1 := by rw [hl]
      _ = (left s i+1)+2 := by ac_rfl
      _ = i+2 := by rw [hn]
    exact (add_right_cancel (hh.trans hp.symm)).le


private theorem unaryTags {s i : V} (h : arity s i = 1) :
    tag s i = 2 ∨ tag s i = 6 ∨ tag s i = 9 ∨ tag s i = 10 := by
  unfold arity at h
  dsimp only at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · assumption
  split at h <;> simp at h

private theorem binaryTags {s i : V} (h : arity s i = 2) :
    tag s i = 3 ∨ tag s i = 4 ∨ tag s i = 5 ∨ tag s i = 7 ∨ tag s i = 8 := by
  unfold arity at h
  dsimp only at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · assumption
  · simp at h

/-- Every formula accepted by the actual term/formula parser licenses the
linear-size F/G compiler equation at that internal token row. -/
theorem good_of_sort {s i : V} (h : sort s i = 2) :
    EAFormulaTemplates.GoodRow skeleton s i := by
  have hne : sort s i ≠ 0 := by rw [h]; simp
  rcases sort_branch hne with ha | ⟨hi,ha,hchild⟩ | ⟨hi,ha,hu,_,hr⟩
  · have := sort_leaf ha
    rw [h] at this
    simp at this
  · have ht : tag s i ≠ 2 := by
      intro hbad
      rw [sort_recur] at h
      by_cases hc : sort s (left s i) = 1 <;> simp [sortStep,ha,hi.ne',hbad,hc] at h
    have tags := unaryTags ha
    rcases tags with h0 | h6 | h9 | h10
    · exact (ht h0).elim
    · exact goodUnary (.inl h6) ha hi (endpoint_pos_of_sort _ _ hchild)
    · exact goodUnary (.inr (.inl h9)) ha hi (endpoint_pos_of_sort _ _ hchild)
    · exact goodUnary (.inr (.inr h10)) ha hi (endpoint_pos_of_sort _ _ hchild)
  · have notTerm (ht : tag s i = 3 ∨ tag s i = 4) : False := by
      rw [sort_recur] at h
      rcases ht with h3 | h4
      · by_cases hc : sort s (left s i) = 1 ∧ sort s (right s i) = 1 <;>
          simp [sortStep,ha,hi.ne',hu,h3,hc] at h
      · by_cases hc : sort s (left s i) = 1 ∧ sort s (right s i) = 1 <;>
          simp [sortStep,ha,hi.ne',hu,h4,hc] at h
    rcases binaryTags ha with h3 | h4 | h5 | h7 | h8
    · exact (notTerm (.inl h3)).elim
    · exact (notTerm (.inr h4)).elim
    · exact goodLeaf h5 (endpoint_pos_of_sort _ _ hne)
    · exact goodBinary (.inl h7) ha hi hu (endpoint_pos_of_sort _ _ hr)
    · exact goodBinary (.inr h8) ha hi hu (endpoint_pos_of_sort _ _ hr)

/-- The checked F and G code equations apply to the paper's concrete
source syntax registry, not merely to a generic list of append operations. -/
theorem F_G_typed (p : EAFormulaTemplates.Templates V) {s i : V}
    (h : sort s i = 2) :
    EAFormulaTemplates.F p skeleton s i =
      EAStrings.append (p.text 0) (EAFormulaTemplates.G p skeleton s i) :=
  EAFormulaTemplates.F_G _ _ (good_of_sort h)

end TruthLib.EATypedFormulaTemplates
