import TruthLib.EASyntax.Names
import TruthLib.EASyntax.Assignments
import TruthLib.EAClosingRepresentations

/-! Closing at an arbitrary internal assignment and at a canonical assignment.
These identities concern literal codes, not the extension of a predicate. -/

namespace TruthLib.EAPaperNumeralSatisfaction
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open EAPaperRawCT EAFixedGraphDisquotation EAFixedGraphWords
open EACanonicalDenseRead EAPaperInstanceGraphClosing EAFieldLexer
open EASuccessorNumeral

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

noncomputable def denseClose (s e : V) : V :=
  EAClosingAssignment.close s (EA.lh (rawTokens s)) e

structure NumeralCloseLaws (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] : Prop where
  sent : ∀ {p : V}, FormulaWord p → ∀ e, SentenceWord (denseClose p e)
  term : ∀ {p : V}, TermWord p → ∀ e, EAPaperInstanceGraph.ClosedWitness (denseClose p e)
  value : ∀ {p : V}, TermWord p → ∀ e, EAPaperRawCT.value (denseClose p e) = wordValue p e
  eq : ∀ {p q : V}, TermWord p → TermWord q → ∀ e,
    denseClose (eql p q) e = eql (denseClose p e) (denseClose q e)
  neg : ∀ {p : V}, FormulaWord p → ∀ e, denseClose (neg p) e = neg (denseClose p e)
  meet : ∀ {p q : V}, FormulaWord p → FormulaWord q → ∀ e,
    denseClose (meet p q) e = meet (denseClose p e) (denseClose q e)
  join : ∀ {p q : V}, FormulaWord p → FormulaWord q → ∀ e,
    denseClose (join p q) e = join (denseClose p e) (denseClose q e)
  bind : ∀ {p : V}, FormulaWord p → ∀ x e, ∃ b,
    OneFree x b ∧ denseClose (ex x p) e = ex x b ∧ denseClose (all x p) e = all x b ∧
    ∀ a, replaceName x b (numeralWord a) = denseClose p (densePut e x a)

end TruthLib.EAPaperNumeralSatisfaction

namespace TruthLib.EASyntax
open FFL.FirstOrder.Arithmetic.EA
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open EAPaperNumeralSatisfaction EAFixedGraphDisquotation
open EACanonicalDenseRead EAPaperInstanceGraphClosing
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- Canonical restriction before closure produces the very same word. -/
theorem close_assign {s : V} (hs : FormulaWord s) (e : V) :
    close s (assign s e) (root s) = denseClose s e := by
  apply EAClosingRepresentations.canonical_eq_dense (assign_legal hs)
  intro x hx
  have hm : x ∈ rawMask s := (maskOf_iff ..).2 hx
  exact (assign_spec s e).2 x (rawMask_bound hm) hm

end TruthLib.EASyntax
