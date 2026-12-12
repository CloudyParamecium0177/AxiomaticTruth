import Std

/-!
# Coded outer disjunction implies sequential induction

The index type may be a nonstandard initial segment. The proof uses local
predecessors and transitivity. It uses neither well-foundedness nor induction
on a predicate involving truth.
-/

namespace PropSnd.Outer

universe u v w

/-- Local order data of a nonempty initial segment. No least-element
principle for external predicates is required. -/
structure Segment (I : Type u) where
  origin : I
  before : I → I → Prop
  consecutive : I → I → Prop
  firstOrPred : ∀ j, j = origin ∨ ∃ i, consecutive i j
  beforeOfNext : ∀ {i j}, consecutive i j → before i j
  transBefore : ∀ {i j k}, before i j → before j k → before i k

/-- The purely logical part of the argument. The auxiliary predicate's
recursion must be proved by a caller. The coded version below derives it
from syntax, compositional truth and exactness of outer disjunction. -/
theorem sequentialOfTruthRecursion {I : Type u} (g : Segment I)
    (U R : I → Prop)
    (recursion : ∀ j, R j ↔ U j ∨ ∃ h, g.before h j ∧ ¬ R h)
    (initial : U g.origin)
    (progress : ∀ {i j}, g.consecutive i j → U i → U j) :
    ∀ j, U j := by
  have allRows : ∀ j, R j := by
    intro j
    apply Classical.byContradiction
    intro bad
    have reject : ¬ U j := fun h => bad ((recursion j).2 (Or.inl h))
    have prior : ∀ h, g.before h j → R h := by
      intro h earlier
      exact Classical.byContradiction (fun hn =>
        bad ((recursion j).2 (Or.inr ⟨h, earlier, hn⟩)))
    rcases g.firstOrPred j with atFirst | ⟨i, adjacent⟩
    · exact reject (atFirst.symm ▸ initial)
    · have earlier := g.beforeOfNext adjacent
      rcases (recursion i).1 (prior i earlier) with good | ⟨h, hi, hn⟩
      · exact reject (progress adjacent good)
      · exact hn (prior h (g.transBefore hi earlier))
  intro j
  rcases (recursion j).1 (allRows j) with good | ⟨h, _, hn⟩
  · exact good
  · exact False.elim (hn (allRows h))

/-- Sentence and sequence operations supplied by a syntax coding. Membership
for a prefix includes precisely its entries, even when entries repeat. -/
structure Syntax (I : Type u) (Sentence : Type v) (Seq : Type w) where
  entry : Seq → I → Sentence
  member : Seq → Sentence → Prop
  neg : Sentence → Sentence
  disj : Sentence → Sentence → Sentence
  outer : Seq → Sentence

/-- A single coded auxiliary sequence together with its negated prefixes.
These are syntactic hypotheses about codes. They contain no truth predicate.
In an application to PA, the input has the given index segment and the row
and prefix codes must be supplied by the chosen arithmetization. -/
structure AuxiliaryRows {I : Type u} {Sentence : Type v} {Seq : Type w}
    (g : Segment I) (s : Syntax I Sentence Seq) (input : Seq) where
  code : Seq
  negPrefix : I → Seq
  members : ∀ j p, s.member (negPrefix j) p ↔
    ∃ i, g.before i j ∧ p = s.neg (s.entry code i)
  equation : ∀ j, s.entry code j =
    s.disj (s.entry input j) (s.outer (negPrefix j))

/-- In particular, exact outer disjunction applies also to the empty prefix.
Every sequence in this interface represents a sequence of sentences. -/
structure TruthLaws {I : Type u} {Sentence : Type v} {Seq : Type w}
    (s : Syntax I Sentence Seq) (T : Sentence → Prop) : Prop where
  neg : ∀ p, T (s.neg p) ↔ ¬ T p
  disj : ∀ p q, T (s.disj p q) ↔ T p ∨ T q
  outer : ∀ seq, T (s.outer seq) ↔ ∃ p, s.member seq p ∧ T p

/-- Exact truth for outer disjunction gives induction along every coded
input for which the arithmetical auxiliary-row construction is available.
The rows' truth recursion is derived here, including both directions. -/
theorem sequentialInductionOfOuter
    {I : Type u} {Sentence : Type v} {Seq : Type w}
    (g : Segment I) (s : Syntax I Sentence Seq) (input : Seq)
    (rows : AuxiliaryRows g s input) (T : Sentence → Prop) (laws : TruthLaws s T)
    (initial : T (s.entry input g.origin))
    (progress : ∀ {i j}, g.consecutive i j → T (s.entry input i) → T (s.entry input j)) :
    ∀ j, T (s.entry input j) := by
  apply sequentialOfTruthRecursion g (fun i => T (s.entry input i))
    (fun i => T (s.entry rows.code i)) ?_ initial progress
  intro j
  have prefixLaw : T (s.outer (rows.negPrefix j)) ↔
      ∃ i, g.before i j ∧ ¬ T (s.entry rows.code i) := by
    constructor
    · intro h
      obtain ⟨p, mem, good⟩ := (laws.outer _).1 h
      obtain ⟨i, earlier, eq⟩ := (rows.members j p).1 mem
      subst p
      exact ⟨i, earlier, (laws.neg _).1 good⟩
    · rintro ⟨i, earlier, bad⟩
      apply (laws.outer _).2
      exact ⟨s.neg (s.entry rows.code i),
        (rows.members j _).2 ⟨i, earlier, rfl⟩, (laws.neg _).2 bad⟩
  calc
    T (s.entry rows.code j) ↔ T (s.disj (s.entry input j) (s.outer (rows.negPrefix j))) := by
      rw [rows.equation j]
    _ ↔ T (s.entry input j) ∨ T (s.outer (rows.negPrefix j)) := laws.disj _ _
    _ ↔ T (s.entry input j) ∨ ∃ i, g.before i j ∧ ¬ T (s.entry rows.code i) := by
      rw [prefixLaw]

end PropSnd.Outer
