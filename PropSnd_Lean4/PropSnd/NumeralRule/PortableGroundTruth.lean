import PropSnd.NumeralRule.PortablePredBoundedInduction

/-! A readout using only the ground fragment needed to interpret the
old named language.  The all-clause is invariant under *any* choice
of numeral system, rather than imposing an identity of numeral codes.
No proof predicate, Gödel numbering of proofs or theory is a field. -/
namespace ATPortableBounded

structure GroundLanguage (A : Type) where
  closedTerm : A → Prop
  sentence : A → Prop
  unary : A → Prop
  eqn : A → A → A
  neg : A → A
  conj : A → A → A
  all : A → A
  value : A → A
  instantiate : A → A → A

structure GroundTruth {A : Type} [OfNat A 0] [OfNat A 1] [Add A] [Mul A] [LT A]
    (L : GroundLanguage A) (T : A → Prop) : Prop where
  eqn : ∀ t u, L.closedTerm t → L.closedTerm u →
    (T (L.eqn t u) ↔ L.value t = L.value u)
  neg : ∀ p, L.sentence p → (T (L.neg p) ↔ ¬ T p)
  conj : ∀ p q, L.sentence p → L.sentence q →
    (T (L.conj p q) ↔ T p ∧ T q)
  all : ∀ p, L.unary p → ∀ f : A → A, (∀ a, L.closedTerm (f a) ∧ L.value (f a) = a) →
    (T (L.all p) ↔ ∀ a, T (L.instantiate (f a) p))
  induction : PredBoundedInduction T

end ATPortableBounded
