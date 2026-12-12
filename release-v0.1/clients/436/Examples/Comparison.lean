import TruthLib.EATruth.Comparison

/-! A binary table that agrees on the legal domain with simple numeral
closure of a compositional source suffices for either target truth predicate.
No CS assumption on that table is needed. In particular this does not assert
that numeral closure of an arbitrary term-witness truth predicate is CS. -/
namespace TruthLib.PublicExamples
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open EAPaperLanguage EATruth EAPaperInstanceGraphClosing EACanonicalDenseRead
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem read_binary_copy (source target : Bool) {T : V → Prop} {D : V → V → Prop}
    (ct : RawCT source T)
    (h : ∀ p a, Legal p a (root p) → (D p a ↔ satisfactionOfNumeral.Eval
      (s := paperStructure (fun v => T (v 0))) ![p,a] Empty.elim)) :
    RawCT target (fun s => (paperTruthFromSatisfaction target).Eval
      (s := paperStructure (fun v => D (v 0) (v 1))) ![s] Empty.elim) := by
  have he := funext fun s => propext ((truthFromSatisfaction_congr target h s).trans
    (via_numeral_closure T target s))
  rw [he]
  exact rebaseTruth_CT source target ct

theorem read_sentence_copy (source target : Bool) {T U : V → Prop}
    (ct : RawCT source T) (h : ∀ z, EAPaperRawCT.SentenceWord z → (U z ↔ T z)) :
    RawCT target (fun s =>
      (rebaseTruth target).Eval (s := paperStructure (fun v => U (v 0))) ![s] Empty.elim) := by
  have he := funext fun s => propext (rebaseTruth_congr target h s)
  rw [he]
  exact rebaseTruth_CT source target ct


/-- The six legal clauses do not enforce typing, whenever a satisfaction
expansion exists. In fact even both truth readings cannot distinguish the
two representatives. This example uses an illegal pair, not a discrepancy
on a well-formed formula and assignment. -/
theorem typing_is_separate {D : V → V → Prop} (hD : TypedCanonicalCS D) :
    ∃ E : V → V → Prop, E ≠ D ∧ CanonicalCS E ∧ ¬TypedCanonicalCS E ∧
      ∀ b s, (paperTruthFromSatisfaction b).Eval
        (s := paperStructure (fun v => E (v 0) (v 1))) ![s] Empty.elim ↔
        (paperTruthFromSatisfaction b).Eval
        (s := paperStructure (fun v => D (v 0) (v 1))) ![s] Empty.elim := by
  let E : V → V → Prop := fun p a => D p a ∨ p = 0
  have good (p a : V) (ha : Legal p a (root p)) : E p a ↔ D p a := by
    obtain ⟨⟨_, hp⟩, _⟩ := (legal_iff_assignment p a).mp ha
    exact or_iff_left (ne_of_gt hp.1.1)
  have bad : ¬TypedCanonicalCS E := by
    intro ht
    have ha := ht.typed 0 0 (.inr rfl)
    obtain ⟨⟨_, hp⟩, _⟩ := (legal_iff_assignment _ _).mp ha
    exact (_root_.lt_irrefl (0:V)) hp.1.1
  refine ⟨E, fun he => bad (he.symm ▸ hD), ?_, bad, fun b => truthFromSatisfaction_congr b good⟩
  exact canonical_of_dense (fun hp _ => good _ _ (assign_legal hp)) hD.clauses.toRawCS

#print axioms typing_is_separate
#print axioms read_binary_copy
#print axioms read_sentence_copy
#print axioms EATruth.via_paper_satisfaction
#print axioms EATruth.canonical_to_truth
end TruthLib.PublicExamples
