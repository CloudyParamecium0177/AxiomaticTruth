import TruthLib.EASatisfactionTransfer

namespace TruthLib.EASatisfactionTransfer

/-- Sort C is the legal open formula codes. Seq is the assignment-code
sort, and Env is the environment-code sort (both may share the domain A).
An illegal assignment contributes no satisfaction. -/
structure OpenSyntax (A C Env Seq : Type) where
  eq : A → A → C
  neg : C → C
  conj : C → C → C
  disj : C → C → C
  ex : A → C → C
  all : A → C → C
  termValue : A → Env → A
  legal : C → Seq → Prop
  fromSeq : C → Seq → Env
  restrict : C → Env → Seq
  put : Env → A → A → Env
  legalRestrict : ∀ p e, legal p (restrict p e)
  restrRoundTrip : ∀ p a, legal p a → restrict p (fromSeq p a) = a

/-- Formulating clauses on an environment after canonical restriction
is equivalent to the same clauses on the assignments themselves when
the arithmetic restriction/reading operations round-trip. -/
def CanonicalRead {A C Env Seq : Type} (S : OpenSyntax A C Env Seq)
    (D : C → Seq → Prop) (p : C) (e : Env) : Prop :=
  D p (S.restrict p e)

structure CSClauses {A C Env Seq : Type} (S : OpenSyntax A C Env Seq)
    (D : C → Seq → Prop) : Prop where
  legal : ∀ p a, D p a → S.legal p a
  eq : ∀ l r e, CanonicalRead S D (S.eq l r) e ↔ S.termValue l e = S.termValue r e
  neg : ∀ p e, CanonicalRead S D (S.neg p) e ↔ ¬ CanonicalRead S D p e
  conj : ∀ p q e, CanonicalRead S D (S.conj p q) e ↔
    CanonicalRead S D p e ∧ CanonicalRead S D q e
  disj : ∀ p q e, CanonicalRead S D (S.disj p q) e ↔
    CanonicalRead S D p e ∨ CanonicalRead S D q e
  ex : ∀ x p e, CanonicalRead S D (S.ex x p) e ↔
    ∃ a, CanonicalRead S D p (S.put e x a)
  all : ∀ x p e, CanonicalRead S D (S.all x p) e ↔
    ∀ a, CanonicalRead S D p (S.put e x a)

/-- The forward closing operations of the manuscript: literal commuting
codes, not semantic compatibility or substitution regularity. Numeral
witness index a is a value here; CT's inst operation supplies its numeral. -/
structure Closing {A C Env Seq : Type} (S : OpenSyntax A C Env Seq) (U : Target A) where
  cls : C → Env → A
  term : A → Env → A
  body : A → C → Env → A
  sentence : ∀ p e, U.sent (cls p e)
  closed : ∀ l e, U.closedTerm (term l e)
  value : ∀ l e, U.termValue (term l e) = S.termValue l e
  eq : ∀ l r e, cls (S.eq l r) e = U.eq (term l e) (term r e)
  neg : ∀ p e, cls (S.neg p) e = U.neg (cls p e)
  conj : ∀ p q e, cls (S.conj p q) e = U.conj (cls p e) (cls q e)
  disj : ∀ p q e, cls (S.disj p q) e = U.disj (cls p e) (cls q e)
  ex : ∀ x p e, cls (S.ex x p) e = U.ex x (body x p e)
  all : ∀ x p e, cls (S.all x p) e = U.all x (body x p e)
  bodyTyped : ∀ x p e, U.quantified x (body x p e)
  inst : ∀ x p e a, U.inst x (body x p e) a = cls p (S.put e x a)
  sameRestriction : ∀ p e, cls p (S.fromSeq p (S.restrict p e)) = cls p e
  witnessAll : ∀ a, U.witness a

def satisfaction {A C Env Seq : Type} (S : OpenSyntax A C Env Seq)
    {U : Target A} (L : Closing S U) (P : A → Prop) (p : C) (a : Seq) : Prop :=
  S.legal p a ∧ P (L.cls p (S.fromSeq p a))

theorem canonical_satisfaction {A C Env Seq : Type} {S : OpenSyntax A C Env Seq}
    {U : Target A} (L : Closing S U) (P : A → Prop) (p : C) (e : Env) :
    CanonicalRead S (satisfaction S L P) p e ↔ P (L.cls p e) := by
  unfold CanonicalRead satisfaction
  simp [S.legalRestrict,L.sameRestriction]

/-- Numeral truth gives binary satisfaction by simultaneous closing.
The hard reparse identities are exposed as syntax-only fields of Closing. -/
theorem ct_numeral_to_cs {A C Env Seq : Type} {S : OpenSyntax A C Env Seq}
    {U : Target A} (L : Closing S U) {P : A → Prop} (ct : CTClauses U P) :
    CSClauses S (satisfaction S L P) := by
  refine ⟨fun _ _ h => h.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l r e
    rw [canonical_satisfaction, L.eq,ct.atom _ _ (L.closed _ _) (L.closed _ _),L.value,L.value]
  · intro p e
    rw [canonical_satisfaction, L.neg,ct.neg _ (L.sentence _ _),canonical_satisfaction]
  · intro p q e
    rw [canonical_satisfaction, L.conj,ct.conj _ _ (L.sentence _ _) (L.sentence _ _),
      canonical_satisfaction,canonical_satisfaction]
  · intro p q e
    rw [canonical_satisfaction, L.disj,ct.disj _ _ (L.sentence _ _) (L.sentence _ _),
      canonical_satisfaction,canonical_satisfaction]
  · intro x p e
    rw [canonical_satisfaction, L.ex,ct.ex _ _ (L.bodyTyped _ _ _)]
    simp [L.witnessAll,L.inst,canonical_satisfaction]
  · intro x p e
    rw [canonical_satisfaction, L.all,ct.all _ _ (L.bodyTyped _ _ _)]
    simp [L.witnessAll,L.inst,canonical_satisfaction]

/-- The manuscript first transports the source truth to numeral witnesses.
An exact F/G compiler with both the source and target instances realizes
that step. This theorem states only the numeral → CS half; it does not
claim that an arbitrary closed-term predicate has a syntactic closing law. -/
theorem csClauses_read_legal {A C Env Seq : Type} {S : OpenSyntax A C Env Seq}
    {D : C → Seq → Prop} {p : C} {a : Seq} (h : S.legal p a) :
    CanonicalRead S D p (S.fromSeq p a) ↔ D p a := by
  unfold CanonicalRead
  rw [S.restrRoundTrip p a h]

end TruthLib.EASatisfactionTransfer
