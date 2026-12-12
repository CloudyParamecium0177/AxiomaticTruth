import TruthLib.EATruth.Language
import TruthLib.EATruth.Clauses
import TruthLib.EASyntax.Numeral
import TruthLib.EAPaperNumeralSatisfaction

/-! Parameter-free closure by numeral instances over an arbitrary model of EA.

A unary defining formula in the arithmetic language with one k-ary
source relation is enough. Its input is always the actual code returned
by the closing graph. No F/G transformation or truth induction occurs in
this step. The binary satisfaction predicate has an exact legal domain.
-/

namespace TruthLib.EATruth
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open EAPaperLanguage EAPaperDefinitionFormulas EAPaperNumeralSatisfaction
open EAPaperInstanceGraphClosing EACanonicalDenseRead EAFixedGraphDisquotation
open EAPaperNumeralClosureComplete

variable {k : ℕ}

/-- Turn a unary formula into a binary one, binding the actual code of
the simultaneously closed formula. Neither the model nor the relation
interpreting the new symbol occurs in this syntax operation. -/
noncomputable def closeWith (φ : PF k 1) : PF k 2 :=
  let cl : PF k 3 := lower (liftAr closingGraph)
  “s a. ∃ c, !cl c s a ∧ !φ c”

/-- The special case in which the given predicate already obeys the
numeral clauses: the only auxiliary arithmetic formula is closing. -/
noncomputable def satisfactionOfNumeral : PF 1 2 :=
  closeWith (lower (sourceAtom 1))

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem closeWith_graph (R : (Fin k → V) → Prop) (φ : PF k 1) (s a : V) :
    (closeWith φ).Eval (s := paperStructure R) ![s,a] Empty.elim ↔
    ∃ c, (V ⊧/![c,s,a] closingGraph) ∧ φ.Eval (s := paperStructure R) ![c] Empty.elim := by
  let _ : Tarski.Structure (paperLang k) V := paperStructure R
  simp [closeWith,lower_eval,liftAr_eval]

/-- This equivalence applies even to *illegal* pairs of codes and any
source relation. In particular it does not depend on a truth axiom. -/
theorem closeWith_eval (R : (Fin k → V) → Prop) (φ : PF k 1) (s a : V) :
    (closeWith φ).Eval (s := paperStructure R) ![s,a] Empty.elim ↔
      sat (fun c => φ.Eval (s := paperStructure R) ![c] Empty.elim) s a := by
  rw [closeWith_graph]
  constructor
  · rintro ⟨c,hc,h⟩
    obtain ⟨i,hi,he⟩ := (closingGraph_exact ![c,s,a]).mp hc
    change Legal s a i at hi
    change c = close s a i at he
    have hr : i = root s := by
      have hh : i+1 = EA.lh (EAFieldLexer.rawTokens s) := hi.1
      rw [root,← hh,add_tsub_cancel_right]
    subst i
    subst c
    exact ⟨hi,h⟩
  · rintro ⟨hi,h⟩
    exact ⟨_, (closingGraph_exact ![close s a (root s),s,a]).mpr ⟨_,hi,rfl⟩, h⟩

theorem closeWith_assign (R : (Fin k → V) → Prop) (φ : PF k 1)
    {s : V} (hs : FormulaWord s) (e : V) :
    (closeWith φ).Eval (s := paperStructure R) ![s,assign s e] Empty.elim ↔
      φ.Eval (s := paperStructure R) ![denseClose s e] Empty.elim := by
  rw [closeWith_eval]
  simp only [sat,assign_legal hs,EASyntax.close_assign hs,true_and]

/-- All six CS clauses follow from *numeral* truth for the unary formula.
The syntax laws are theorems of the EA development, not hypotheses. -/
theorem closeWith_CS (R : (Fin k → V) → Prop) (φ : PF k 1)
    (ct : RawCT false (fun c => φ.Eval (s := paperStructure R) ![c] Empty.elim)) :
    TypedCanonicalCS (fun s a =>
      (closeWith φ).Eval (s := paperStructure R) ![s,a] Empty.elim) := by
  have he := funext (fun s => funext (fun a => propext (closeWith_eval R φ s a)))
  rw [he]
  exact ⟨fun _ _ h => h.1, numeralCT_defines_canonicalCS ct exactNumeralLaws⟩

theorem numeralTruth_defines_CS {T : V → Prop} (ct : RawCT false T) :
    TypedCanonicalCS (fun s a =>
      satisfactionOfNumeral.Eval (s := paperStructure (fun v => T (v 0))) ![s,a] Empty.elim) := by
  apply closeWith_CS
  have h : (fun c => (lower (sourceAtom 1)).Eval
      (s := paperStructure (fun v => T (v 0))) ![c] Empty.elim) = T := by
    ext c
    rw [lower_eval,sourceAtom_eval]
    rfl
  rwa [h]

end TruthLib.EATruth
