import TruthLib.RigidityArithmeticUpperInternalPrefix

/-! Internally coded stable blockwise merge, using disjoint original
outer-to-inner slot ranges. Data fields retain old slots, not just tags. -/
namespace TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Zero-based block index, with the suffix beginning at binder i
retaining the block in which i lies. -/
noncomputable def level (v i : M) : M := blocks v - blocks (takeLast v (len v - i))

noncomputable def levelGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “z v i. ∃ l d u B C, !lenDef l v ∧ !subDef d l i ∧ !takeLastDef u v d ∧
    !blocksGraph B v ∧ !blocksGraph C u ∧ !subDef z B C”

theorem eval_levelGraph (z v i : M) : levelGraph.val.Eval ![z,v,i] Empty.elim ↔ z = level v i := by
  simp [levelGraph,level,InternalPrefix.blocks_graph_iff]

instance level.definable : 𝚺ᴬ₁-Function₂ (level : M → M → M) :=
  (show 𝚺ᴬ₁-Function₂ (level : M → M → M) via levelGraph from .mk fun v => by
    have hv : (![v 0,v 1,v 2] : Fin 3 → M) = v := (Matrix.fun_eq_vec_three v).symm
    rw [← hv]
    exact eval_levelGraph (v 0) (v 1) (v 2)).to_definable

noncomputable def state (i j o : M) : M := ⟪i,⟪j,o⟫⟫
noncomputable def left (z : M) : M := π₁ z
noncomputable def right (z : M) : M := π₁ (π₂ z)
noncomputable def output (z : M) : M := π₂ (π₂ z)
noncomputable def entry (slot tag : M) : M := ⟪slot,tag⟫
noncomputable def slot (r : M) : M := π₁ r
noncomputable def tag (r : M) : M := π₂ r

private def takeLeft (v w i j : M) : Prop :=
  len w ≤ j ∨ (i < len v ∧ level v i ≤ level w j)

noncomputable def step (v w z : M) : M := by
  classical
  exact if takeLeft v w (left z) (right z) then
    state (left z+1) (right z) (concat (output z) (entry (left z) v.[left z]))
  else
    state (left z) (right z+1) (concat (output z) (entry (len v + right z) w.[right z]))

private def stateGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “z i j o. ∃ r, !pairDef r j o ∧ !pairDef z i r”

private theorem eval_stateGraph (z i j o : M) :
    stateGraph.val.Eval ![z,i,j,o] Empty.elim ↔ z = state i j o := by
  simp [stateGraph,state]

set_option maxHeartbeats 180000 in
private noncomputable def stepGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “z v w x. ∃ i j o lv lw bv bw tv tw,
    !pi₁Def i x ∧ !pi₂Def o x ∧ !pi₁Def j o ∧ ∃ tail,
    !pi₂Def tail o ∧ !lenDef lv v ∧ !lenDef lw w ∧
    !levelGraph bv v i ∧ !levelGraph bw w j ∧ !nthDef tv v i ∧ !nthDef tw w j ∧
    (((lw ≤ j ∨ (i < lv ∧ bv ≤ bw)) ∧ ∃ e out,
        !pairDef e i tv ∧ !concatDef out tail e ∧ !stateGraph z (i+1) j out) ∨
     ((j < lw ∧ (lv ≤ i ∨ bw < bv)) ∧ ∃ e out,
        !pairDef e (lv+j) tw ∧ !concatDef out tail e ∧ !stateGraph z i (j+1) out))”

set_option maxHeartbeats 180000 in
private theorem eval_stepGraph (z v w x : M) :
    stepGraph.val.Eval ![z,v,w,x] Empty.elim ↔ z = step v w x := by
  simp [stepGraph,eval_levelGraph,eval_stateGraph]
  have hN : (right x < len w ∧ (len v ≤ left x ∨ level w (right x) < level v (left x))) ↔
      ¬ takeLeft v w (left x) (right x) := by
    constructor
    · rintro ⟨hl,hr⟩ (h | ⟨hi,hlev⟩)
      · exact (not_le_of_gt hl) h
      · rcases hr with h | h
        · exact (not_le_of_gt hi) h
        · exact (not_le_of_gt h) hlev
    · intro h
      have hw : right x < len w := lt_of_not_ge (fun hh => h (Or.inl hh))
      by_cases hv : left x < len v
      · exact ⟨hw,Or.inr (lt_of_not_ge (fun hh => h (Or.inr ⟨hv,hh⟩)))⟩
      · exact ⟨hw,Or.inl (le_of_not_gt hv)⟩
  change (takeLeft v w (left x) (right x) ∧
      z = state (left x+1) (right x) (concat (output x) (entry (left x) v.[left x])) ∨
      (right x < len w ∧ (len v ≤ left x ∨ level w (right x) < level v (left x))) ∧
      z = state (left x) (right x+1) (concat (output x) (entry (len v+right x) w.[right x]))) ↔
      z = step v w x
  rw [hN]
  by_cases h : takeLeft v w (left x) (right x) <;> simp [step,h]

private noncomputable def blueprint : PR.Blueprint 2 where
  zero := stateGraph.rew (Rew.subst ![#0,↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)])
  succ := stepGraph.rew (Rew.subst ![#0,#3,#4,#1])

private noncomputable def construction : PR.Construction M blueprint where
  zero _ := state 0 0 0
  succ a _ x := step (a 0) (a 1) x
  zero_defined := .mk fun v => by simp [blueprint,eval_stateGraph]
  succ_defined := .mk fun v => by simp [blueprint,eval_stepGraph]

noncomputable def stage (v w k : M) : M := construction.result ![v,w] k

@[simp] theorem stage_zero (v w : M) : stage v w 0 = state 0 0 0 := by
  simp [stage,construction]

@[simp] theorem stage_succ (v w k : M) : stage v w (k+1) = step v w (stage v w k) := by
  simp [stage,construction]

def StageTrace (v w t : M) : Prop := (construction (M := M)).CSeq ![v,w] t

theorem stage_trace (v w k z : M) :
    z = stage v w k ↔ ∃ t, StageTrace v w t ∧ ⟪k,z⟫ ∈ t :=
  (construction (M := M)).result_graph ![v,w] z k

noncomputable def schedule (v w : M) : M := output (stage v w (len v + len w))

instance stage.definable : 𝚺ᴬ₁-Function₃ (stage : M → M → M → M) := by
  let G : 𝚺ᴬ₁.Semisentence 4 := blueprint.resultDef.rew (Rew.subst ![#0,#3,#1,#2])
  refine (show 𝚺ᴬ₁-Function₃ (stage : M → M → M → M) via G from .mk fun v => ?_).to_definable
  simp [G,stage,(construction (M := M)).result_defined_iff]

@[simp] theorem left_state (i j o : M) : left (state i j o) = i := by simp [state,left]
@[simp] theorem right_state (i j o : M) : right (state i j o) = j := by simp [state,right]
@[simp] theorem output_state (i j o : M) : output (state i j o) = o := by simp [state,output]
@[simp] theorem slot_entry (i b : M) : slot (entry i b) = i := by simp [slot,entry]
@[simp] theorem tag_entry (i b : M) : tag (entry i b) = b := by simp [tag,entry]

instance left.definable : 𝚺ᴬ₁-Function₁ (left : M → M) := by unfold left; definability
instance right.definable : 𝚺ᴬ₁-Function₁ (right : M → M) := by unfold right; definability
instance output.definable : 𝚺ᴬ₁-Function₁ (output : M → M) := by unfold output; definability
instance slot.definable : 𝚺ᴬ₁-Function₁ (slot : M → M) := by unfold slot; definability
instance tag.definable : 𝚺ᴬ₁-Function₁ (tag : M → M) := by unfold tag; definability

theorem stage_consumption (v w k : M) (hk : k ≤ len v + len w) :
    let z := stage v w k
    left z ≤ len v ∧ right z ≤ len w ∧ left z + right z = k ∧ len (output z) = k := by
  suffices ∀ k : M, k ≤ len v + len w →
      let z := stage v w k
      left z ≤ len v ∧ right z ≤ len w ∧ left z + right z = k ∧ len (output z) = k from this k hk
  apply ISigma1.sigma1_succ_induction
  · definability
  · simp
  · intro k ih h
    obtain ⟨hl,hr,hs,ho⟩ := ih (le_trans (lt_add_one _).le h)
    let z := stage v w k
    change left z ≤ len v at hl
    change right z ≤ len w at hr
    change left z + right z = k at hs
    change len (output z) = k at ho
    have hlt : left z + right z < len v + len w := by
      rw [hs]; exact lt_of_lt_of_le (lt_add_one _) h
    rw [stage_succ]
    change left (step v w z) ≤ len v ∧ right (step v w z) ≤ len w ∧
        left (step v w z) + right (step v w z) = k+1 ∧ len (output (step v w z)) = k+1
    unfold step
    split_ifs with he
    · have hleft : left z < len v := by
        rcases he with he | ⟨hleft,_⟩
        · have hre : right z = len w := le_antisymm hr he
          simpa [hre] using hlt
        · exact hleft
      refine ⟨by simpa using (lt_iff_succ_le.mp hleft),by simpa using hr,?_,by simp [ho]⟩
      simp only [left_state,right_state]
      rw [show left z + 1 + right z = left z + right z + 1 by ac_rfl,hs]
    · have hright : right z < len w := lt_of_not_ge (fun hh => he (Or.inl hh))
      refine ⟨by simpa using hl,by simpa using (lt_iff_succ_le.mp hright),?_,by simp [ho]⟩
      simp only [left_state,right_state]
      rw [← add_assoc,hs]

theorem schedule_len (v w : M) : len (schedule v w) = len v + len w :=
  (stage_consumption v w _ (le_refl _)).2.2.2

theorem stage_final_indices (v w : M) :
    left (stage v w (len v + len w)) = len v ∧ right (stage v w (len v + len w)) = len w := by
  obtain ⟨hl,hr,hs,_⟩ := stage_consumption v w (len v + len w) (le_refl _)
  refine ⟨le_antisymm hl ?_,le_antisymm hr ?_⟩
  · by_contra! h
    exact (Arithmetic.lt_irrefl _) (hs ▸ add_lt_add_of_lt_of_le h hr)
  · by_contra! h
    exact (Arithmetic.lt_irrefl _) (hs ▸ add_lt_add_of_le_of_lt hl h)

@[simp] theorem level_zero (v : M) : level v 0 = 0 := by simp [level]

theorem suffix_blocks_le (v k : M) : blocks (takeLast v k) ≤ blocks v := by
  induction v using adjoin_ISigma1.sigma1_succ_induction
  · definability
  case nil => simp
  case adjoin b v ih =>
    rw [takeLast_adjoin]
    split_ifs with h
    · rfl
    · exact ih.trans (by simp only [blocks_adjoin]; split_ifs <;> simp)

private theorem suffix_form {v i : M} (hi : i < len v) :
    takeLast v (len v - i) = v.[i] ∷ takeLast v (len v - (i+1)) := by
  have hlen : len v - (i+1) + 1 = len v - i := by
    simpa using (Arithmetic.sub_succ_add_succ hi (0:M))
  have hlt : len v - (i+1) < len v :=
    lt_of_lt_of_le (lt_add_one _) (hlen ▸ Arithmetic.sub_le_self (len v) i)
  rw [← hlen]
  rw [takeLast_succ_of_lt hlt,hlen]
  congr 2
  exact Arithmetic.sub_remove_left (Arithmetic.sub_spec_of_ge hi.le)

theorem level_succ {v i : M} (hi : i+1 < len v) :
    level v (i+1) = if v.[i] = v.[i+1] then level v i else level v i + 1 := by
  let s := takeLast v (len v - (i+1))
  have hne : s ≠ 0 := by
    intro h
    have hl := congrArg len h
    change len (takeLast v (len v - (i+1))) = len (0:M) at hl
    rw [len_takeLast (Arithmetic.sub_le_self _ _)] at hl
    exact (ne_of_gt (Arithmetic.pos_sub_iff_lt.mpr hi)) (by simpa using hl)
  have htag : s.[0] = v.[i+1] := by
    change (takeLast v (len v-(i+1))).[0] = v.[i+1]
    simp only [suffix_form hi,nth_adjoin_zero]
  have hp : takeLast v (len v-i) = v.[i] ∷ s := suffix_form ((lt_add_one i).trans hi)
  change blocks v - blocks s = if v.[i] = v.[i+1] then
      blocks v - blocks (takeLast v (len v-i)) else blocks v - blocks (takeLast v (len v-i)) + 1
  rw [hp,blocks_adjoin,htag]
  by_cases h : v.[i] = v.[i+1]
  · simp [h,hne]
  · simp only [hne,h,false_or,ite_false]
    have hle := suffix_blocks_le v (len v-i)
    rw [hp,blocks_adjoin,htag] at hle
    have hb : blocks s < blocks v := lt_iff_succ_le.mpr (by simpa [hne,h] using hle)
    simpa [h] using (Arithmetic.sub_succ_add_succ hb (0:M)).symm

/-- Every emitted slot is in the exact consumed initial segment of
one of the two disjoint old variable ranges, with its literal tag. -/
def GoodEntries (v w z : M) : Prop :=
  ∀ t < len (output z),
    (∃ i < left z, i < len v ∧ (output z).[t] = entry i v.[i]) ∨
    (∃ j < right z, j < len w ∧ (output z).[t] = entry (len v+j) w.[j])

instance entry.definable : 𝚺ᴬ₁-Function₂ (entry : M → M → M) := by unfold entry; definability

instance GoodEntries.definable : 𝚺ᴬ₁-Relation₃ (GoodEntries : M → M → M → Prop) := by
  unfold GoodEntries
  definability

private theorem split_append {o e t : M} (ht : t < len (concat o e)) :
    t < len o ∨ t = len o := by
  exact lt_or_eq_of_le (lt_succ_iff_le.mp (by simpa using ht))

theorem stage_goodEntries (v w k : M) (hk : k ≤ len v + len w) :
    GoodEntries v w (stage v w k) := by
  suffices ∀ k, k ≤ len v+len w → GoodEntries v w (stage v w k) from this k hk
  apply ISigma1.sigma1_succ_induction
  · definability
  · simp [GoodEntries]
  · intro k ih hk
    let z := stage v w k
    have ho := ih (le_trans (lt_add_one k).le hk)
    change GoodEntries v w z at ho
    obtain ⟨hl,hr,hs,_⟩ := stage_consumption v w k (le_trans (lt_add_one k).le hk)
    have hlt : left z + right z < len v + len w := by
      change left (stage v w k) + right (stage v w k) < len v + len w
      rw [hs]; exact lt_of_lt_of_le (lt_add_one k) hk
    rw [stage_succ]
    change GoodEntries v w (step v w z)
    unfold step
    split_ifs with h
    · have hleft : left z < len v := by
        rcases h with he | ⟨hleft,_⟩
        · have hre : right z = len w := le_antisymm hr he
          simpa [hre] using hlt
        · exact hleft
      intro t ht
      simp only [output_state,left_state,right_state] at ht ⊢
      rcases split_append ht with hi | rfl
      · rw [concat_nth_lt _ _ hi]
        rcases ho t hi with ⟨i,h₁,h₂,h₃⟩ | h₁
        · exact Or.inl ⟨i,h₁.trans (lt_add_one _),h₂,h₃⟩
        · exact Or.inr h₁
      · exact Or.inl ⟨_,lt_add_one _,hleft,by simp⟩
    · have hright : right z < len w := lt_of_not_ge (fun he => h (Or.inl he))
      intro t ht
      simp only [output_state,left_state,right_state] at ht ⊢
      rcases split_append ht with hi | rfl
      · rw [concat_nth_lt _ _ hi]
        rcases ho t hi with h₁ | ⟨j,h₁,h₂,h₃⟩
        · exact Or.inl h₁
        · exact Or.inr ⟨j,h₁.trans (lt_add_one _),h₂,h₃⟩
      · exact Or.inr ⟨_,lt_add_one _,hright,by simp⟩

/-- Every consumed ordinal has actually been emitted. -/
def Covers (v w z : M) : Prop :=
  (∀ i < left z, ∃ t < len (output z), (output z).[t] = entry i v.[i]) ∧
  (∀ j < right z, ∃ t < len (output z), (output z).[t] = entry (len v+j) w.[j])

instance Covers.definable : 𝚺ᴬ₁-Relation₃ (Covers : M → M → M → Prop) := by
  unfold Covers
  definability

private theorem persists {o e y : M} (h : ∃ t < len o, o.[t] = y) :
    ∃ t < len (concat o e), (concat o e).[t] = y := by
  obtain ⟨t,hi,he⟩ := h
  exact ⟨t,by simpa using hi.trans (lt_add_one _),(concat_nth_lt _ _ hi).trans he⟩

theorem stage_covers (v w k : M) : Covers v w (stage v w k) := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [Covers]
  case succ k ih =>
    rw [stage_succ]
    let z := stage v w k
    change Covers v w z at ih
    change Covers v w (step v w z)
    unfold step
    split_ifs
    · constructor
      · intro i hi
        simp only [left_state] at hi
        simp only [output_state]
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hi | rfl
        · exact persists (ih.1 i hi)
        · exact ⟨len (output z),by simp,by simp⟩
      · intro j hj
        simp only [right_state] at hj
        simp only [output_state]
        exact persists (ih.2 j hj)
    · constructor
      · intro i hi
        simp only [left_state] at hi
        simp only [output_state]
        exact persists (ih.1 i hi)
      · intro j hj
        simp only [right_state] at hj
        simp only [output_state]
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with hj | rfl
        · exact persists (ih.2 j hj)
        · exact ⟨len (output z),by simp,by simp⟩

theorem schedule_covers (v w : M) :
    (∀ i < len v, ∃ t < len (schedule v w), (schedule v w).[t] = entry i v.[i]) ∧
    (∀ j < len w, ∃ t < len (schedule v w), (schedule v w).[t] = entry (len v+j) w.[j]) := by
  have h := stage_covers v w (len v + len w)
  simpa only [Covers,(stage_final_indices v w).1,(stage_final_indices v w).2,schedule] using h

theorem level_mono {v i j : M} (hij : i ≤ j) (hj : j < len v) : level v i ≤ level v j := by
  suffices ∀ j, i ≤ j → j < len v → level v i ≤ level v j from this j hij hj
  apply ISigma1.sigma1_succ_induction
  · definability
  · intro hi _
    have h0 : i = 0 := le_antisymm hi (Arithmetic.zero_le (x := i))
    simp [h0]
  · intro j ih hj hlen
    rcases eq_or_lt_of_le hj with rfl | hi
    · exact le_rfl
    · have hprev := ih (lt_succ_iff_le.mp hi) ((lt_add_one j).trans hlen)
      apply hprev.trans
      rw [level_succ hlen]
      split_ifs <;> simp

theorem blocks_positive_of_nonzero {v : M} (hv : v ≠ 0) : 0 < blocks v := by
  suffices ∀ v : M, v ≠ 0 → 0 < blocks v from this v hv
  apply adjoin_ISigma1.sigma1_succ_induction
  · definability
  · simp
  · intro b v ih _
    rw [blocks_adjoin]
    split_ifs with h
    · exact (Arithmetic.zero_le (x := blocks v)).trans_lt (lt_add_one _)
    · exact ih (fun h0 => h (Or.inl h0))

theorem level_lt_blocks {v i : M} (hi : i < len v) : level v i < blocks v := by
  let u := takeLast v (len v-i)
  have hpos : (0:M) < len v-i := Arithmetic.pos_sub_iff_lt.mpr hi
  have hne : u ≠ 0 := by
    intro h
    have he := congrArg len h
    change len (takeLast v (len v-i)) = len (0:M) at he
    rw [len_takeLast (Arithmetic.sub_le_self _ _)] at he
    exact (ne_of_gt hpos) (by simpa using he)
  have hle : blocks u ≤ blocks v := suffix_blocks_le _ _
  change blocks v - blocks u < blocks v
  have he := Arithmetic.sub_add_self_of_le hle
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (blocks_positive_of_nonzero hne)) (by rw [he])

theorem tag_eq_mod_level {v i : M} (hb : Bits v) (hzero : v.[0] = 0)
    (hi : i < len v) : v.[i] = level v i % 2 := by
  suffices ∀ i, i < len v → v.[i] = level v i % 2 from this i hi
  apply ISigma1.sigma1_succ_induction
  · definability
  · intro _
    simp [hzero]
  · intro i ih hi
    have hprev := ih ((lt_add_one i).trans hi)
    rw [level_succ hi]
    by_cases ht : v.[i] = v.[i+1]
    · rw [ite_eq_left ht]
      exact ht.symm.trans hprev
    · rw [ite_eq_right ht,Arithmetic.mod_add (by simp),← hprev]
      rcases hb i ((lt_add_one i).trans hi) with h0 | h1
      · rcases hb (i+1) hi with q0 | q1
        · exact (ht (h0.trans q0.symm)).elim
        · simp [h0,q1]
      · rcases hb (i+1) hi with q0 | q1
        · simp [h1,q0,one_add_one_eq_two]
        · exact (ht (h1.trans q1.symm)).elim

noncomputable def entryLevel (v w r : M) : M := by
  classical
  exact if slot r < len v then level v (slot r) else level w (slot r - len v)

private noncomputable def entryLevelGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y v w r. ∃ i l, !pi₁Def i r ∧ !lenDef l v ∧
    ((i < l ∧ !levelGraph y v i) ∨
      (l ≤ i ∧ ∃ j, !subDef j i l ∧ !levelGraph y w j))”

private theorem eval_entryLevelGraph (y v w r : M) :
    entryLevelGraph.val.Eval ![y,v,w,r] Empty.elim ↔ y = entryLevel v w r := by
  simp [entryLevelGraph,eval_levelGraph,entryLevel,slot]
  by_cases h : π₁ r < len v
  · simp [h]
  · simp [h,le_of_not_gt h]

instance entryLevel.definable : 𝚺ᴬ₁-Function₃ (entryLevel : M → M → M → M) :=
  (show 𝚺ᴬ₁-Function₃ (entryLevel : M → M → M → M) via entryLevelGraph from .mk fun v => by
    have h : (![v 0,v 1,v 2,v 3] : Fin 4 → M) = v := by
      apply funext; simp [Fin.forall_fin_succ]
    rw [←h]
    exact eval_entryLevelGraph (v 0) (v 1) (v 2) (v 3)).to_definable

theorem entryLevel_left {v w i b : M} (hi : i < len v) :
    entryLevel v w (entry i b) = level v i := by simp [entryLevel,hi]

theorem entryLevel_right (v w i b : M) :
    entryLevel v w (entry (len v+i) b) = level w i := by simp [entryLevel]

def Sorted (v w o : M) : Prop :=
  ∀ i < len o, ∀ j < len o, i < j → entryLevel v w o.[i] ≤ entryLevel v w o.[j]

instance Sorted.definable : 𝚺ᴬ₁-Relation₃ (Sorted : M → M → M → Prop) := by
  unfold Sorted; definability

def Frontier (v w z : M) : Prop :=
  ∀ i < len (output z),
    (left z < len v → entryLevel v w (output z).[i] ≤ level v (left z)) ∧
    (right z < len w → entryLevel v w (output z).[i] ≤ level w (right z))

instance Frontier.definable : 𝚺ᴬ₁-Relation₃ (Frontier : M → M → M → Prop) := by
  unfold Frontier; definability

private theorem sorted_append {v w o e : M} (h : Sorted v w o)
    (hf : ∀ i < len o, entryLevel v w o.[i] ≤ entryLevel v w e) :
    Sorted v w (concat o e) := by
  intro i hi j hj hij
  rcases split_append hj with hl | rfl
  · have hm := hij.trans hl
    rw [concat_nth_lt _ _ hm, concat_nth_lt _ _ hl]
    exact h i hm j hl hij
  · rw [concat_nth_lt _ _ hij,concat_nth_len]
    exact hf i hij

theorem stage_sorted_frontier (v w k : M) (hk : k ≤ len v + len w) :
    Sorted v w (output (stage v w k)) ∧ Frontier v w (stage v w k) := by
  suffices ∀ k, k ≤ len v+len w → Sorted v w (output (stage v w k)) ∧ Frontier v w (stage v w k)
    from this k hk
  apply ISigma1.sigma1_succ_induction
  · definability
  · simp [Sorted,Frontier]
  · intro k ih hk
    let z := stage v w k
    have hp : k ≤ len v+len w := le_trans (lt_add_one k).le hk
    obtain ⟨hs,hf⟩ := ih hp
    change Sorted v w (output z) at hs
    change Frontier v w z at hf
    obtain ⟨hl,hr,he,_⟩ := stage_consumption v w k hp
    have hlt : left z + right z < len v + len w := by
      change left (stage v w k) + right (stage v w k) < _
      rw [he]; exact lt_of_lt_of_le (lt_add_one k) hk
    rw [stage_succ]
    change Sorted v w (output (step v w z)) ∧ Frontier v w (step v w z)
    unfold step
    split_ifs with pick
    · have hv : left z < len v := by
        rcases pick with h | ⟨h,_⟩
        · have hh : right z = len w := le_antisymm hr h
          simpa [hh] using hlt
        · exact h
      let e := entry (left z) v.[left z]
      have hE : entryLevel v w e = level v (left z) := entryLevel_left hv
      have hNext : left z + 1 < len v → level v (left z) ≤ level v (left z+1) :=
        fun h => level_mono (lt_add_one _).le h
      have hOther : right z < len w → level v (left z) ≤ level w (right z) := by
        intro hh
        rcases pick with hp | ⟨_,hp⟩
        · exact ((not_le_of_gt hh) hp).elim
        · exact hp
      refine ⟨?_,?_⟩
      · simpa only [output_state] using sorted_append hs (e := e) (fun i hi => by rw [hE]; exact (hf i hi).1 hv)
      · intro i hi
        simp only [output_state,left_state,right_state] at hi ⊢
        change (_ → entryLevel v w (concat (output z) e).[i] ≤ _) ∧
          (_ → entryLevel v w (concat (output z) e).[i] ≤ _)
        rcases split_append hi with hi | rfl
        · rw [concat_nth_lt _ _ hi]
          exact ⟨fun h => ((hf i hi).1 hv).trans (hNext h),(hf i hi).2⟩
        · rw [concat_nth_len,hE]
          exact ⟨hNext,hOther⟩
    · have hw : right z < len w := lt_of_not_ge (fun h => pick (Or.inl h))
      let e := entry (len v+right z) w.[right z]
      have hE : entryLevel v w e = level w (right z) := entryLevel_right v w _ _
      have hNext : right z + 1 < len w → level w (right z) ≤ level w (right z+1) :=
        fun h => level_mono (lt_add_one _).le h
      have hOther : left z < len v → level w (right z) ≤ level v (left z) :=
        fun h => le_of_lt (lt_of_not_ge (fun h' => pick (Or.inr ⟨h,h'⟩)))
      refine ⟨?_,?_⟩
      · simpa only [output_state] using sorted_append hs (e := e) (fun i hi => by rw [hE]; exact (hf i hi).2 hw)
      · intro i hi
        simp only [output_state,left_state,right_state] at hi ⊢
        change (_ → entryLevel v w (concat (output z) e).[i] ≤ _) ∧
          (_ → entryLevel v w (concat (output z) e).[i] ≤ _)
        rcases split_append hi with hi | rfl
        · rw [concat_nth_lt _ _ hi]
          exact ⟨(hf i hi).1,fun h => ((hf i hi).2 hw).trans (hNext h)⟩
        · rw [concat_nth_len,hE]
          exact ⟨hOther,hNext⟩

theorem schedule_sorted (v w : M) : Sorted v w (schedule v w) :=
  (stage_sorted_frontier v w _ (le_refl _)).1

/-- Stable ordering inside each of the two original operand ranges. -/
def Stable (v o : M) : Prop :=
  ∀ i < len o, ∀ j < len o, i < j →
    ((slot o.[i] < len v ∧ slot o.[j] < len v) ∨
      (len v ≤ slot o.[i] ∧ len v ≤ slot o.[j])) →
    slot o.[i] < slot o.[j]

instance Stable.definable : 𝚺ᴬ₁-Relation (Stable : M → M → Prop) := by
  unfold Stable; definability

private theorem stable_append {v o e : M} (h : Stable v o)
    (hf : ∀ i < len o,
      ((slot o.[i] < len v ∧ slot e < len v) ∨ (len v ≤ slot o.[i] ∧ len v ≤ slot e)) →
      slot o.[i] < slot e) : Stable v (concat o e) := by
  intro i hi j hj hij hp
  rcases split_append hj with hl | rfl
  · have hm := hij.trans hl
    rw [concat_nth_lt _ _ hm, concat_nth_lt _ _ hl] at hp ⊢
    exact h i hm j hl hij hp
  · rw [concat_nth_lt _ _ hij,concat_nth_len] at hp ⊢
    exact hf i hij hp

theorem stage_stable (v w k : M) (hk : k ≤ len v + len w) : Stable v (output (stage v w k)) := by
  suffices ∀ k, k ≤ len v+len w → Stable v (output (stage v w k)) from this k hk
  apply ISigma1.sigma1_succ_induction
  · definability
  · simp [Stable]
  · intro k ih h
    let z := stage v w k
    have hk : k ≤ len v+len w := le_trans (lt_add_one _).le h
    have ho : Stable v (output z) := ih hk
    have hg : GoodEntries v w z := stage_goodEntries v w k hk
    obtain ⟨hl,hr,he,_⟩ := stage_consumption v w k hk
    have hlt : left z + right z < len v + len w := by
      change left (stage v w k) + right (stage v w k) < _
      rw [he]; exact lt_of_lt_of_le (lt_add_one k) h
    rw [stage_succ]
    change Stable v (output (step v w z))
    unfold step
    split_ifs with pick
    · have hv : left z < len v := by
        rcases pick with hh | ⟨hh,_⟩
        · have hh' : right z = len w := le_antisymm hr hh
          simpa [hh'] using hlt
        · exact hh
      rw [output_state]
      apply stable_append ho
      intro i hi hp
      simp only [slot_entry] at hp ⊢
      have hleft : slot (output z).[i] < len v := by
        rcases hp with ⟨h,_⟩ | ⟨_,h⟩
        · exact h
        · exact ((not_le_of_gt hv) h).elim
      rcases hg i hi with ⟨a,ha,_,hA⟩ | ⟨a,_,_,hA⟩
      · simpa [hA] using ha
      · rw [hA,slot_entry] at hleft
        exact ((not_le_of_gt hleft) le_self_add).elim
    · rw [output_state]
      apply stable_append ho
      intro i hi hp
      simp only [slot_entry] at hp ⊢
      have hright : len v ≤ slot (output z).[i] := by
        rcases hp with ⟨_,h⟩ | ⟨h,_⟩
        · exact ((not_le_of_gt h) le_self_add).elim
        · exact h
      rcases hg i hi with ⟨a,_,ha,hA⟩ | ⟨a,ha,_,hA⟩
      · rw [hA,slot_entry] at hright
        exact ((not_le_of_gt ha) hright).elim
      · rw [hA,slot_entry]
        simpa [add_comm] using (add_lt_add_left ha (len v))

theorem schedule_stable (v w : M) : Stable v (schedule v w) :=
  stage_stable v w _ (le_refl _)

theorem schedule_slot_injective {v w i j : M}
    (hi : i < len (schedule v w)) (hj : j < len (schedule v w))
    (he : slot (schedule v w).[i] = slot (schedule v w).[j]) : i = j := by
  rcases lt_trichotomy i j with ho | heq | ho
  · have hs := schedule_stable v w i hi j hj ho
    by_cases h : slot (schedule v w).[i] < len v
    · exact ((ne_of_lt (hs (Or.inl ⟨h,he ▸ h⟩))) he).elim
    · have hh := le_of_not_gt h
      exact ((ne_of_lt (hs (Or.inr ⟨hh,he ▸ hh⟩))) he).elim
  · exact heq
  · have hs := schedule_stable v w j hj i hi ho
    by_cases h : slot (schedule v w).[i] < len v
    · exact ((ne_of_gt (hs (Or.inl ⟨he ▸ h,h⟩))) he).elim
    · have hh := le_of_not_gt h
      exact ((ne_of_gt (hs (Or.inr ⟨he ▸ hh,hh⟩))) he).elim


noncomputable def stageGraph : 𝚺ᴬ₁.Semisentence 4 :=
  blueprint.resultDef.rew (Rew.subst ![#0,#3,#1,#2])

theorem stageGraph_iff (z v w k : M) : stageGraph.val.Eval ![z,v,w,k] Empty.elim ↔ z = stage v w k := by
  simp [stageGraph,stage,(construction (M := M)).result_defined_iff]

end TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
