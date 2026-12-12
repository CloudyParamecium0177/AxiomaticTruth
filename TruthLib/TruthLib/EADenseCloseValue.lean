import TruthLib.EAClosingDenseConstructors
import TruthLib.EATermTypedSplice
import TruthLib.EAFreeSplice

namespace TruthLib.EADenseCloseValue
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EAStrings EATypedPrefix EAFieldLexer EALiteralSubstitution EAWordScan
open EAClosingFusion EAClosingDenseConstructors EAPaperNumeralSatisfaction
open EAFixedGraphDisquotation EASuccessorNumeral EAPaperLeafChildGraph
open EAPaperInstanceGraph EATypedTermValues

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

private theorem term_children_unary {s i : V} (h : sort s i = 1) (hi : 0 < i) (ha : arity s i = 1) :
    tag s i = 2 ∧ sort s (left s i) = 1 := by
  have hs := unary_sorts hi ha (by simp [h])
  have hc := hs.2.symm.trans h
  exact ⟨by by_contra hn; simp [hc,hn] at hs, hc⟩

private theorem term_children_binary {s i : V} (h : sort s i = 1) (hi : 0 < i) (ha : arity s i = 2)
    (he : 1 < endpoint s (left s i)) :
    (tag s i = 3 ∨ tag s i = 4) ∧ sort s (left s i) = 1 ∧ sort s (right s i) = 1 := by
  obtain ⟨k,hL,hR,hK⟩ := binary_sorts hi ha he (by simp [h])
  rcases hK with ⟨hs,hk,_⟩ | ⟨_,_,hc⟩ | ⟨_,_,hc⟩
  · exact ⟨hs,hL.trans hk,hR.trans hk⟩
  all_goals simp [h] at hc

theorem term_subrow (s j : V) : ∀ i, sort s i = 1 → InTree s i j → sort s j = 1 := by
  have hP : LocallyDelta0Pred (fun i : V => sort s i = 1 → InTree s i j → sort s j = 1) :=
    (LocallyDelta0.eq (sort_locallyDelta0.comp₂ (.const s) (.var 0)) (.const 1)).imp <|
      (inTree_locallyDelta0.rel_comp₂ (.var 0) (.const j)).imp <|
        LocallyDelta0.eq (.const (sort s j)) (.const 1)
  apply LocallyDelta0Pred.order_induction hP
  intro i ih hs htree
  rcases sort_branch (show sort s i ≠ 0 by simp [hs]) with h | h | h
  · have he : endpoint s i = i+1 := EAPrefixEndpoints.endpoint_leaf arity arity_locallyDelta0 h
    have hh : i ≤ j := le_of_add_le_add_right (he ▸ htree.2)
    exact (le_antisymm htree.1 hh).symm ▸ hs
  · obtain ⟨hi,ha,_⟩ := h
    rcases (inTree_unary hi ha).mp htree with e | hh
    · exact e.symm ▸ hs
    · exact ih _ (left_lt hi) (term_children_unary hs hi ha).2 hh
  · obtain ⟨hi,ha,he,_,_⟩ := h
    rcases (inTree_binary hi ha he).mp htree with e | hl | hr
    · exact e.symm ▸ hs
    · exact ih _ (left_lt hi) (term_children_binary hs hi ha he).2.1 hl
    · exact ih _ (right_lt hi he) (term_children_binary hs hi ha he).2.2 hr

private theorem term_not_binds {s i x : V} (hs : sort s i = 1) : ¬ BindsAt s i x := by
  intro hb
  have bad : arity s i ≠ 3 := fun h => by have h' := sort_invalid h; simp [hs] at h'
  have ha : arity s i = 1 := by
    unfold arity at bad ⊢
    dsimp only at bad ⊢
    rcases hb.1 with h | h <;> simp_all
  rcases sort_branch (show sort s i ≠ 0 by simp [hs]) with h | h | h
  · simp [ha] at h
  · have ht := (term_children_unary hs h.1 h.2.1).1
    rcases hb.1 with h | h <;> simp [ht] at h
  · simp [ha] at h

theorem sent {s : V} (h : FormulaWord s) (e : V) :
    EAPaperRawCT.SentenceWord (denseClose s e) := by
  obtain ⟨n,hn⟩ := h
  rw [dense_as_act hn]
  exact EASyntax.act_closed hn (by simp) (EAClosingAssignment.replacement_local e)
    le_self_add (fun y _ => ⟨EAClosingQuantifierDense.dense_cap s e y,EAPaperRawCT.numeral_closed _⟩)

theorem term {s : V} (h : TermWord s) (e : V) :
    ClosedWitness (denseClose s e) := by
  obtain ⟨n,hn⟩ := h
  rw [dense_as_act hn]
  exact EASyntax.act_closed hn (by simp) (EAClosingAssignment.replacement_local e)
    le_self_add (fun y _ => ⟨EAClosingQuantifierDense.dense_cap s e y,EAPaperRawCT.numeral_closed _⟩)

theorem value {s : V} (h : TermWord s) (e : V) :
    EAPaperRawCT.value (denseClose s e) = wordValue s e := by
  obtain ⟨n,hn⟩ := h
  rw [dense_as_act hn]
  have hV := reparse_replacementWord_value_local (e:=e) (f:=0) hn.1
    (pred_lt_self_of_pos hn.2.1)
    (le_self_add : log s+1 ≤ EAClosingAssignment.width s e)
    (EAClosingAssignment.replacement_local e) (EAClosingQuantifierDense.dense_cap s e) (by
      dsimp only
      intro j _ hj htag
      let a := tokenize s (log s) n
      have hfree : FreeOcc a (n-1) j (name a j) := by
        refine ⟨hj,htag,rfl,?_⟩
        intro k _ hk _
        exact term_not_binds (term_subrow a k (n-1) hn.2.2.2 hk)
      have hsel : selected a (n-1) (tokenWord s (log s) n) (EAClosingAssignment.replacement e) j =
          numeralWord (EA.znth e (name a j)) := ite_eq_left ⟨hfree,numeralWord_pos _⟩
      let w := selected a (n-1) (tokenWord s (log s) n) (EAClosingAssignment.replacement e) j
      change ∃ m, ParsedPacket w m 1 ∧
        EATypedTermValues.value a e j = EATypedTermValues.value (tokenize w (log w) m) 0 (m-1)
      dsimp only [w]
      simp only [hsel]
      refine ⟨_,(EAClosingFusion.numeral_packet _).1,?_⟩
      rw [value_var htag,add_tsub_cancel_right,← rawTokens_of_complete (numeralWord_lex_complete _)]
      exact (numeralWord_closed_value _ (0:V)).2.1.symm) hn.2.2.2
  rw [wordValue_root hn.1]
  exact hV.2.symm

end TruthLib.EADenseCloseValue
