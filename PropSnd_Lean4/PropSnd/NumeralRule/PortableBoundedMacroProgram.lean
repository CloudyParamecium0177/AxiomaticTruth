import PropSnd.NumeralRule.PortableBoundedProgram
import PropSnd.NumeralRule.PortableBoundedMacro

namespace PropSnd.NumeralRule.PortableBounded
open ATPortableBounded
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic

def arguments {n : Nat} : {k : Nat} → (Fin k → Term n) → Program
  | 0, _ => .zero
  | k+1, w => .plus (.pair (termInto (w 0)).compile (arguments (fun i : Fin k => w i.succ))) .one

def macroDecide : MacroFormula n → Program
  | .atom a => decideBounded (formulaInto a)
  | .neg a => reject (macroDecide a)
  | .conj a b => .testAnd (macroDecide a) (macroDecide b)
  | .exLt t a => reject (.allBelow (reject (.call (macroDecide a) (.plus .arg .one))) (termInto t).compile .arg)
  | .call a w => .call (macroDecide a) (arguments w)

def macroCutoffOf (a : MacroFormula 1) : Program :=
  .call (macroDecide a) (.plus (.pair .arg .zero) .one)

section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem arguments_eval {n k : Nat} (w : Fin k → Term n) (e : Fin n → V) :
    (arguments w).eval (matrixToVec e) = matrixToVec (fun i => (w i).val e) := by
  induction k with
  | zero => simp [arguments,Matrix.empty_eq]
  | succ k ih =>
    simp only [arguments,Program.eval_plus,Program.eval_pair,Program.eval_one,ih]
    change ⟪(termInto (w 0)).val (matrixToVec e),_⟫ + 1 = _
    rw [termInto_models, matrixToVec_succ]
    rfl

private theorem matrix_push_macro (x : V) (e : Fin n → V) :
    matrixToVec (Fin.cases x e) = adjoin x (matrixToVec e) := by
  have he : (Fin.cases x e : Fin (n+1) → V) = x :> e := by
    funext i; cases i using Fin.cases <;> rfl
  rw [he,matrixToVec_succ]
  rfl

theorem macroDecide_correct (a : MacroFormula n) (e : Fin n → V) :
    (macroDecide a).eval (matrixToVec e) = 1 ↔ a.holds e := by
  induction a with
  | atom p =>
    exact (decideBounded_correct (fun _ => False) _ (formulaInto_pure p) _).trans
      (formulaInto_models (fun _ => False) p e)
  | neg a ih => simp [macroDecide,MacroFormula.holds,ih]
  | conj a b ha hb => simp [macroDecide,MacroFormula.holds,ha,hb]
  | call a w ih =>
    simp only [macroDecide,Program.eval_call,arguments_eval,MacroFormula.holds]
    exact ih _
  | exLt t a ih =>
    classical
    have ht : (termInto t).compile.eval (matrixToVec e) = t.val e := termInto_models t e
    have hh (x : V) : (macroDecide a).eval (adjoin x (matrixToVec e)) = 1 ↔
        a.holds (Fin.cases x e) := by rw [← matrix_push_macro]; exact ih _
    simp [macroDecide,MacroFormula.holds, ht, ← adjoin_def,hh]

theorem macroCutoffOf_correct (a : MacroFormula 1) (x : V) :
    (macroCutoffOf a).eval x = 1 ↔ a.holds ![x] := by
  have h : matrixToVec (![x] : Fin 1 → V) = adjoin x 0 := by simp [matrixToVec_succ]
  simpa [macroCutoffOf,h,adjoin_def] using macroDecide_correct a ![x]

#print axioms macroCutoffOf_correct
end
end PropSnd.NumeralRule.PortableBounded
