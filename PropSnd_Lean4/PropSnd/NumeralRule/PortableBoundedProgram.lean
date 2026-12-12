import Foundation.FirstOrder.Bootstrapping.Syntax.Term.Typed
import PropSnd.NumeralRule.PureBoundedProgram
import PropSnd.NumeralRule.PortableBoundedSyntax

/-! Old PA model interpretation of exactly the portable, code-free
arithmetic trees; the corresponding one-input program is explicit. -/
namespace PropSnd.NumeralRule.PortableBounded
open ATPortableBounded
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic

def termInto : Term n → BTerm n
  | .var i => .var i
  | .zero => .zero
  | .one => .succ .zero
  | .add a b => .add (termInto a) (termInto b)
  | .mul a b => .mul (termInto a) (termInto b)

def formulaInto : Formula n → BFormula n
  | .eq a b => .eqt (termInto a) (termInto b)
  | .less a b => .less (termInto a) (termInto b)
  | .neg a => .neg (formulaInto a)
  | .conj a b => .conj (formulaInto a) (formulaInto b)
  | .exLt t a => .exLt (termInto t) (formulaInto a)

theorem formulaInto_pure (p : Formula n) : pureSyntax (formulaInto p) := by
  induction p <;> simp_all [pureSyntax, formulaInto]

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem matrix_push (x : V) (e : Fin n → V) :
    matrixToVec (Fin.cases x e) = adjoin x (matrixToVec e) := by
  have he : (Fin.cases x e : Fin (n+1) → V) = x :> e := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [he, matrixToVec_succ]
  rfl

theorem termInto_models (t : Term n) (e : Fin n → V) :
    (termInto t).val (matrixToVec e) = t.val e := by
  induction t with
  | var j => simp [termInto, BTerm.compile, BTerm.val, Term.val]
  | zero => rfl
  | one => simp [termInto, BTerm.compile, BTerm.val,Term.val]
  | add a b ia ib => simp [termInto,BTerm.compile,BTerm.val,Term.val, ← ia, ← ib]
  | mul a b ia ib => simp [termInto,BTerm.compile,BTerm.val,Term.val, ← ia, ← ib]

theorem formulaInto_models (T : V → Prop) (p : Formula n) (e : Fin n → V) :
    (formulaInto p).holds T (matrixToVec e) ↔ p.holds e := by
  induction p with
  | eq a b => simp [formulaInto,BFormula.holds,Formula.holds,termInto_models]
  | less a b => simp [formulaInto,BFormula.holds,Formula.holds,termInto_models]
  | neg a ih => simp [formulaInto,BFormula.holds,Formula.holds,ih]
  | conj a b ia ib => simp [formulaInto,BFormula.holds,Formula.holds,ia,ib]
  | exLt t a ih =>
    simp only [formulaInto,BFormula.holds,Formula.holds,termInto_models]
    apply exists_congr
    intro x
    rw [← matrix_push]
    exact and_congr_right (fun _ => ih (Fin.cases x e))

def cutoffOf (p : Formula 1) : Program := unaryBoundedTest (formulaInto p)

theorem cutoffOf_correct (p : Formula 1) (x : V) :
    (cutoffOf p).eval x = 1 ↔ p.holds ![x] := by
  rw [cutoffOf, unaryBoundedTest_correct (fun _ => False) _ (formulaInto_pure p)]
  have he : matrixToVec (![x] : Fin 1 → V) = adjoin x (0:V) := by simp [matrixToVec_succ]
  rw [← he]
  exact formulaInto_models (fun _ => False) p ![x]

theorem cutoffOf_least (p : Formula 1) (n j : V) :
    (BoundedCutoff.inclusive (cutoffOf p)).eval n = j+1 ↔
      j ≤ n ∧ p.holds ![j] ∧ ∀ i < j, ¬ p.holds ![i] := by
  simp only [BoundedCutoff.inclusive_least,cutoffOf_correct,ne_eq]

end PropSnd.NumeralRule.PortableBounded
