import TruthLib.RigidityArithmeticUpperPrefixMerge

/-! The stable blockwise schedule is a same-cutoff prenex merge. -/
namespace TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private def tagsBlueprint : VecRec.Blueprint 0 where
  nil := .mkSigma “y. y = 0”
  adjoin := .mkSigma “y r rs ih. ∃ t, !pi₂Def t r ∧ !adjoinDef y t ih”

private noncomputable def tagsConstruction : VecRec.Construction M tagsBlueprint where
  nil _ := 0
  adjoin _ r _ ih := tag r ∷ ih
  nil_defined := .mk fun v => by simp [tagsBlueprint]
  adjoin_defined := .mk fun v => by simp [tagsBlueprint,tag]

noncomputable def tags (o : M) : M := tagsConstruction.result ![] o

instance tags.definable : 𝚺ᴬ₁-Function₁ (tags : M → M) :=
  (show 𝚺ᴬ₁-Function₁ (tags : M → M) via tagsBlueprint.resultDef from
    tagsConstruction.result_defined).to_definable

@[simp] theorem tags_zero : tags (0:M) = 0 := by simp [tags,tagsConstruction]

@[simp] theorem tags_adjoin (x o : M) : tags (x ∷ o) = tag x ∷ tags o := by
  simp [tags,tagsConstruction]

@[simp] theorem tags_len (o : M) : len (tags o) = len o := by
  induction o using adjoin_ISigma1.sigma1_succ_induction
  · definability
  case nil => simp
  case adjoin x o ih => simp [ih]

theorem tags_nth {o i : M} (hi : i < len o) : (tags o).[i] = tag o.[i] := by
  induction o using adjoin_ISigma1.sigma1_succ_induction generalizing i
  · definability
  case nil => simp at hi
  case adjoin x o ih =>
    rcases zero_or_succ i with rfl | ⟨i,rfl⟩
    · simp
    · simpa using ih (i := i) (by simpa using hi)

def Ranked (v w o b : M) : Prop :=
  ∀ i < len o, tag o.[i] = entryLevel v w o.[i] % 2 ∧ entryLevel v w o.[i] < b

instance Ranked.definable : 𝚺ᴬ₁-Relation₄ (Ranked : M → M → M → M → Prop) := by
  unfold Ranked; definability

private theorem sorted_tail {v w x o : M} (h : Sorted v w (x ∷ o)) : Sorted v w o := by
  intro i hi j hj hij
  simpa using h (i+1) (by simpa using hi) (j+1) (by simpa using hj) (by simpa using hij)

private theorem ranked_tail {v w x o b : M} (h : Ranked v w (x ∷ o) b) : Ranked v w o b := by
  intro i hi
  simpa using h (i+1) (by simpa using hi)

/-- A nondecreasing sequence of block ordinals spends a new block only
when its tag changes, which forces a strict increase of ordinal. -/
theorem blocks_add_head_le {v w o b : M} (hs : Sorted v w o) (hr : Ranked v w o b)
    (h : o ≠ 0) : blocks (tags o) + entryLevel v w o.[0] ≤ b := by
  suffices ∀ o, Sorted v w o → Ranked v w o b → o ≠ 0 →
      blocks (tags o) + entryLevel v w o.[0] ≤ b from this o hs hr h
  apply adjoin_ISigma1.sigma1_succ_induction
  · definability
  · simp
  · intro x o ih hs hr _
    have h0 := hr 0 (by simp)
    simp only [nth_adjoin_zero] at h0 ⊢
    by_cases h : o = 0
    · subst o
      simpa [add_comm] using ((lt_iff_succ_le).mp h0.2)
    · have hpos : (0:M) < len o := by
        exact pos_iff_ne_zero.mpr (fun he => h (len_zero_iff_eq_nil.mp he))
      have nh : tags o ≠ 0 := by
        intro he
        have hl := congrArg len he
        simp at hl
        exact h hl
      have h1 := hr 1 (by simpa using hpos)
      simp only [nth_adjoin_one] at h1
      have hh := ih (sorted_tail hs) (ranked_tail hr) h
      have hmono := hs 0 (by simp) 1 (by simpa using hpos) (by simp)
      simp only [nth_adjoin_zero,nth_adjoin_one] at hmono
      rw [tags_adjoin,blocks_adjoin,tags_nth hpos]
      by_cases heq : tag x = tag o.[0]
      · have ho : blocks (tags o) + entryLevel v w x ≤ blocks (tags o) + entryLevel v w o.[0] := by
          simpa [add_comm] using (add_le_add_left hmono (blocks (tags o)))
        simpa [nh,heq] using ho.trans hh
      · have hlt : entryLevel v w x < entryLevel v w o.[0] := by
          rcases lt_or_eq_of_le hmono with hlt | hEq
          · exact hlt
          · exact (heq (by rw [h0.1,h1.1,hEq])).elim
        have hab : blocks (tags o) + 1 + entryLevel v w x ≤
            blocks (tags o) + entryLevel v w o.[0] := calc
          _ = blocks (tags o) + (entryLevel v w x + 1) := by ac_rfl
          _ ≤ _ := by simpa [add_comm] using (add_le_add_left (lt_iff_succ_le.mp hlt) (blocks (tags o)))
        simpa [nh,heq] using hab.trans hh

private theorem schedule_ranked (v w : M) (hv : Bits v) (hw : Bits w)
    (hV : v.[0] = 0) (hW : w.[0] = 0) : Ranked v w (schedule v w) (max (blocks v) (blocks w)) := by
  intro i hi
  have hg := stage_goodEntries v w (len v+len w) (le_refl _)
  change i < len (output (stage v w (len v+len w))) at hi
  rcases hg i hi with ⟨a,_,ha,h⟩ | ⟨a,_,ha,h⟩
  · simp only [schedule]
    rw [h,tag_entry,entryLevel_left ha]
    exact ⟨tag_eq_mod_level hv hV ha,(level_lt_blocks ha).trans_le (le_max_left _ _)⟩
  · simp only [schedule]
    rw [h,tag_entry,entryLevel_right]
    exact ⟨tag_eq_mod_level hw hW ha,(level_lt_blocks ha).trans_le (le_max_right _ _)⟩

private theorem stage_first_tag (v w k : M) (hV : v.[0] = 0) (hW : w.[0] = 0)
    (hk : k ≤ len v + len w) (hk0 : k ≠ 0) :
    tag (output (stage v w k)).[0] = 0 := by
  suffices ∀ k, k ≤ len v+len w → k ≠ 0 → tag (output (stage v w k)).[0] = 0
    from this k hk hk0
  apply ISigma1.sigma1_succ_induction
  · definability
  · simp
  · intro k ih hk _
    rw [stage_succ]
    by_cases hz : k = 0
    · subst k
      rw [stage_zero]
      unfold step
      split_ifs <;> simp [hV,hW]
    · have hp := le_trans (lt_add_one k).le hk
      have ho : 0 < len (output (stage v w k)) := by
        rw [(stage_consumption v w k hp).2.2.2]
        exact pos_iff_ne_zero.mpr hz
      unfold step
      split_ifs <;> rw [output_state,concat_nth_lt _ _ ho] <;> exact ih hp hz

theorem schedule_rank (v w : M) (hv : Bits v) (hw : Bits w)
    (hV : v.[0] = 0) (hW : w.[0] = 0) :
    sigmaRank (tags (schedule v w)) ≤ max (blocks v) (blocks w) := by
  by_cases h : schedule v w = 0
  · simp [h,sigmaRank]
  · have hh := blocks_add_head_le (schedule_sorted v w) (schedule_ranked v w hv hw hV hW) h
    have hp : (0:M) < len (schedule v w) := by
      exact pos_iff_ne_zero.mpr (fun he => h (len_zero_iff_eq_nil.mp he))
    have he : len v+len w ≠ 0 := (ne_of_gt hp) ∘ (schedule_len v w).trans
    have hh' := stage_first_tag v w _ hV hW (le_refl _) he
    change tag (schedule v w).[0] = 0 at hh'
    unfold sigmaRank
    rw [tags_nth hp,hh']
    simp only [or_true,ite_true]
    exact le_trans (le_self_add : blocks (tags (schedule v w)) ≤ _) hh


def tagsGraph : 𝚺ᴬ₁.Semisentence 2 := tagsBlueprint.resultDef

theorem tagsGraph_iff (y o : M) : tagsGraph.val.Eval ![y,o] Empty.elim ↔ y = tags o :=
  (tagsConstruction (M := M)).eval_resultDef ![y,o]

end TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
