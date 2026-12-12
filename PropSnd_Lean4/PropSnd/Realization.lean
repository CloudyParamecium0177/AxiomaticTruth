import Std

/-!
The last use of PropSnd in the selector argument, over an arbitrary index
type. In the intended interpretation it is the domain of a model of PA.
There is no induction on that type, nor an induction principle for truth.

The argument `certificate` concerns provability of a propositional
implication. When interpreting this lemma in a nonstandard model, the
predicate `Pr` must be *that model's internal* provability predicate.
An external Lean proof tree on a list is not a value of that predicate.
-/

namespace PropSnd.Realization

universe u v

structure PropositionalTruth (S : Type v) where
  holds : S → Prop
  conj : S → S → S
  impl : S → S → S
  bicond : S → S → S
  holds_conj : ∀ x y, holds (conj x y) ↔ (holds x ∧ holds y)
  holds_impl : ∀ x y, holds (impl x y) ↔ (holds x → holds y)
  holds_bicond : ∀ x y, holds (bicond x y) ↔ (holds x ↔ holds y)

/-- If each admissible numeral instance has the indicated closed certificate,
    composition and soundness compute the truth of the existential sentence.
    The guard also deals with witnesses outside the bound. -/
theorem exact_of_instance_proofs {I : Type u} {S : Type v}
    (C : PropositionalTruth S) (Pr : S → Prop)
    (sound : ∀ f, Pr f → C.holds f)
    (admissible : I → Prop) (bound row payload : I → S) (anchors output : S)
    (anchorsHold : C.holds anchors)
    (boundCorrect : ∀ i, C.holds (bound i) ↔ admissible i)
    (existsClause : C.holds output ↔ ∃ i, C.holds (C.conj (bound i) (row i)))
    (certificate : ∀ i, admissible i →
      Pr (C.impl anchors (C.bicond (row i) (payload i)))) :
    C.holds output ↔ ∃ i, admissible i ∧ C.holds (payload i) := by
  have select : ∀ i, admissible i → (C.holds (row i) ↔ C.holds (payload i)) := by
    intro i hi
    have implication := sound _ (certificate i hi)
    have equivalence := (C.holds_impl _ _).mp implication anchorsHold
    exact (C.holds_bicond _ _).mp equivalence
  constructor
  · intro hout
    obtain ⟨i, hi⟩ := existsClause.mp hout
    obtain ⟨hb, hr⟩ := (C.holds_conj _ _).mp hi
    have ha := (boundCorrect i).mp hb
    exact ⟨i, ha, (select i ha).mp hr⟩
  · rintro ⟨i, ha, hf⟩
    apply existsClause.mpr
    exact ⟨i, (C.holds_conj _ _).mpr ⟨(boundCorrect i).mpr ha, (select i ha).mpr hf⟩⟩

end PropSnd.Realization
