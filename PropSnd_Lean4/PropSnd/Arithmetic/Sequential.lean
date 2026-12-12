import PropSnd.Arithmetic.Truth
import PropSnd.Outer

namespace PropSnd.Arithmetic
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- The total graph of the single selector program, including illegal inputs.
Sentence closure is asserted on its intended domain. -/
def selectorTotalSentence : Sentence ℒₒᵣ :=
  let graph := (Program.selector .arg).graph
  “∀ s, ∃ f, !graph f s ∧ (∀ g, !graph g s → g=f) ∧ (!sentenceSeqDef s → !sentenceDef f)”

theorem paSelectorTotal : 𝗣𝗔 ⊢ selectorTotalSentence := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁)) (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M inst h
  simpa [selectorTotalSentence, models_iff, (Program.impl (V := M) (Program.selector .arg)).spec.iff] using
    (sentD (V := M))

instance : Language.DefinablePred ℒₒᵣ (SentSeq (V := V)) :=
  (show DefinedPred SentSeq sentenceSeqDef from ⟨eval_sentenceSeq⟩).to_definable

theorem TruthLaws.disj {T : V → Prop} (ct : TruthLaws T) {p q : V} (hp : Sent p) (hq : Sent q) :
    T (Code.or p q) ↔ T p ∨ T q := by
  change T (Code.neg (Code.and (Code.neg p) (Code.neg q))) ↔ _
  rw [ct.neg _ (sentAnd _ _ (sentNeg _ hp) (sentNeg _ hq)),ct.and _ _ (sentNeg _ hp) (sentNeg _ hq),
    ct.neg _ hp,ct.neg _ hq]
  tauto

private def rowStep : Program :=
  .neg (.disj (.entry Program.par Program.k) (.call (.selector .arg) Program.acc))

private noncomputable def negPrefix (s j : V) := Program.tab rowStep j s
private noncomputable def auxRow (s j : V) := Code.or (nth s j) (D (negPrefix s j))

private theorem prefix_succ (s j : V) : negPrefix s (j+1) = concat (negPrefix s j) (Code.neg (auxRow s j)) := by
  simp [negPrefix,Program.tab_succ,rowStep,auxRow,D,Program.par,Program.k,Program.acc]

private theorem prefix_entry (s j h : V) (lt : h < j) : nth (negPrefix s j) h = Code.neg (auxRow s h) := by
  rw [negPrefix,Program.tab_entry _ _ _ _ lt]
  simp [rowStep,auxRow,D,negPrefix,Program.par,Program.k,Program.acc]

private theorem prefix_closed {s : V} (hs : SentSeq s) (j : V) : SentSeq (negPrefix s j) := by
  induction j using paInd
  · unfold negPrefix; arith_def
  case z => simp [negPrefix,SentSeq]
  case step j ih =>
    intro i hi
    have le : i ≤ j := lt_succ_iff_le.mp (by simpa [negPrefix] using hi)
    rcases lt_or_eq_of_le le with h | rfl
    · rw [prefix_succ,concat_nth_lt _ _ (by simpa [negPrefix] using h)]
      exact ih i (by simpa [negPrefix] using h)
    · rw [prefix_succ,concat_nth_len' _ _ (show len (negPrefix s i)=i from Program.len_tab _ _ _)]
      exact sentNeg _ (sentOr _ _ (sentEntry hs _) (sentD _ ih))

/-- Sequential induction along every *internally coded* list of sentences.
The only PA induction in the auxiliary-row argument concerns syntax. -/
theorem sequentialInduction {T : V → Prop} (ct : TruthLaws T) (s : V) (hs : SentSeq s)
    (initial : T (nth s 0)) (step : ∀ i, i+1 < len s → T (nth s i) → T (nth s (i+1))) :
    ∀ j < len s, T (nth s j) := by
  intro j hj
  have positive := lt_of_le_of_lt (zero_le j) hj
  let I := {i : V // i < len s}
  let g : PropSnd.Outer.Segment I := {
    origin := ⟨0,positive⟩
    before := fun i j => i.val < j.val
    consecutive := fun i j => j.val = i.val+1
    firstOrPred := by
      intro i
      rcases zero_or_succ i.val with eq | ⟨k,eq⟩
      · exact Or.inl (Subtype.ext eq)
      · exact Or.inr ⟨⟨k,lt_trans (by simp : k<k+1) (eq ▸ i.property)⟩,eq⟩
    beforeOfNext := by intro i j e; simp [e]
    transBefore := fun hi hj => lt_trans hi hj }
  apply PropSnd.Outer.sequentialOfTruthRecursion g (fun i => T (nth s i.val)) (fun i => T (auxRow s i.val))
    ?_ initial ?_ ⟨j,hj⟩
  · intro i
    change T (Code.or (nth s i.val) (D (negPrefix s i.val))) ↔ T (nth s i.val) ∨ ∃ h : I, h.val < i.val ∧ ¬T (auxRow s h.val)
    rw [ct.disj (sentEntry hs _) (sentD _ (prefix_closed hs _)),exactDisjunction ct _ (prefix_closed hs _)]
    apply or_congr_right
    constructor
    · rintro ⟨h,lt,good⟩
      have hi : h < i.val := by simpa [negPrefix] using lt
      rw [prefix_entry _ _ _ hi] at good
      exact ⟨⟨h,hi.trans i.property⟩,hi,(ct.neg _ (sentOr _ _ (sentEntry hs _) (sentD _ (prefix_closed hs _)))).mp good⟩
    · rintro ⟨h,lt,bad⟩
      have hi : h.val < i.val := lt
      refine ⟨h.val,by simpa [negPrefix] using hi,?_⟩
      rw [prefix_entry _ _ _ hi]
      exact (ct.neg _ (sentOr _ _ (sentEntry hs _) (sentD _ (prefix_closed hs _)))).mpr bad
  · intro i k eq good
    change k.val=i.val+1 at eq
    rw [eq]; exact step _ (eq ▸ k.property) good

end PropSnd.Arithmetic
