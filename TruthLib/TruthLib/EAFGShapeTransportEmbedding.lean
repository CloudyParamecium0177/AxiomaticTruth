import TruthLib.EAFGShapeTransport
import TruthLib.EATypedTokenEmbedding

namespace TruthLib.EAFGShapeTransport
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EATypedPrefix EATypedFormulaTemplates EAFormulaTemplates
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

private theorem formulaChildren {s i : V} (hs : sort s i = 2) (ht : logicalTag s i ≠ 0) :
    (0 < i ∧ sort s (left s i) = 2) ∧
    ((logicalTag s i = 2 ∨ logicalTag s i = 3) →
      1 < endpoint s (left s i) ∧ sort s (right s i) = 2) := by
  have hn : sort s i ≠ 0 := by simp [hs]
  have nt : tag s i ≠ 5 := fun he => ht (by simp [logicalTag,he])
  rcases sort_branch hn with ha | ⟨hi,ha,_⟩ | ⟨hi,ha,hu,_,_⟩
  · have := sort_leaf ha
    simp_all
  · have tagN : tag s i = 2 ∨ tag s i = 6 ∨ tag s i = 9 ∨ tag s i = 10 := by
      unfold arity at ha; dsimp only at ha
      split at ha
      · simp at ha
      split at ha
      · simp at ha
      split at ha
      · simp at ha
      split at ha
      · assumption
      split at ha <;> simp at ha
    rcases tagN with h2 | h6 | h9 | h10
    · rw [sort_recur] at hs
      by_cases hl : sort s (left s i) = 1 <;> simp [sortStep,ha,hi.ne',h2,hl] at hs
    all_goals
      constructor
      · exact ⟨hi,(sort_unary_formula hi ha (by simp_all)).1 hs⟩
      · simp_all [logicalTag]
  · have tagB : tag s i = 3 ∨ tag s i = 4 ∨ tag s i = 5 ∨ tag s i = 7 ∨ tag s i = 8 := by
      unfold arity at ha; dsimp only at ha
      split at ha
      · simp at ha
      split at ha
      · simp at ha
      split at ha
      · simp at ha
      split at ha
      · simp at ha
      split at ha
      · assumption
      · simp at ha
    have h78 : tag s i = 7 ∨ tag s i = 8 := by
      rcases tagB with h | h | h | h | h
      · rw [sort_recur] at hs
        by_cases hl : sort s (left s i) = 1 ∧ sort s (right s i) = 1 <;> simp [sortStep,ha,hi.ne',hu,h,hl] at hs
      · rw [sort_recur] at hs
        by_cases hl : sort s (left s i) = 1 ∧ sort s (right s i) = 1 <;> simp [sortStep,ha,hi.ne',hu,h,hl] at hs
      · exact (nt h).elim
      · exact .inl h
      · exact .inr h
    have hh := (sort_binary_formula hi ha h78 hu).1 hs
    exact ⟨⟨hi,hh.1⟩,fun _ => ⟨hu,hh.2⟩⟩

/-- A literal token window supplied by re-lexing has the same compiled
logical formula at every parsed formula row, including nonstandard ones. -/
theorem tokenEmbedding (p : Templates V) {s t d i : V}
    (h : TokenEmbedding s t d) (hi : i < EA.lh s) (hs : sort s i = 2) :
    F p skeleton s i = F p skeleton t (d+i) ∧
    G p skeleton s i = G p skeleton t (d+i) := by
  let R (i j : V) := i < EA.lh s ∧ sort s i = 2 ∧ j = d+i
  have rel : ShapeRelation s t (EA.lh t) R := by
    constructor
    · let i := LocallyDelta0Function.var (V := V) (1 : Fin 2)
      let j := LocallyDelta0Function.var (V := V) (0 : Fin 2)
      exact (LocallyDelta0.lt i (.const (EA.lh s))).and
        ((LocallyDelta0.eq (sort_locallyDelta0.comp₂ (.const s) i) (.const 2)).and
          (LocallyDelta0.eq j (LocallyDelta0Function.add.comp₂ (.const d) i)))
    · intro i j hr
      exact hr.2.2.symm ▸ (h.2.2 i hr.1).1
    · exact fun hr => hr.2.1
    · intro i j hr
      obtain ⟨hh,hf,rfl⟩ := hr
      exact (h.subtree i hh (by simp [hf])).1.trans hf
    · intro i j hr
      obtain ⟨hh,_,rfl⟩ := hr
      simp [logicalTag,h.tag_eq hh]
    · intro i j hr hn
      obtain ⟨hh,hf,rfl⟩ := hr
      have hc := (formulaChildren hf hn).1
      refine ⟨(left_lt hc.1).trans hh,hc.2,?_⟩
      exact add_tsub_assoc_of_le (pos_iff_one_le.mp hc.1) d
    · intro i j hr ht
      obtain ⟨hh,hf,rfl⟩ := hr
      have hn : logicalTag s i ≠ 0 := by rcases ht with e | e <;> rw [e] <;> simp
      have hc := formulaChildren hf hn
      have hu := hc.2 ht
      have hleft : left t (d+i) = d+left s i := add_tsub_assoc_of_le (pos_iff_one_le.mp hc.1.1) d
      have he := (h.subtree (left s i) ((left_lt (s := s) hc.1.1).trans hh) (by simp [hc.1.2])).2
      have h₂ : (2:V) ≤ endpoint s (left s i) := by rw [← one_add_one_eq_two]; exact lt_iff_succ_le.mp hu.1
      refine ⟨(right_lt hc.1.1 hu.1).trans hh,hu.2,?_⟩
      unfold right
      rw [hleft,he, add_tsub_assoc_of_le h₂ d]
  exact transport p rel ⟨hi,hs,rfl⟩

end TruthLib.EAFGShapeTransport
