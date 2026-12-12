import PropSnd.NumeralRule.PortableBoundedSyntax

namespace ATPortableBounded

def Term.mapVars (w : Fin n → Term m) : Term n → Term m
  | .var i => w i
  | .zero => .zero
  | .one => .one
  | .add a b => .add (a.mapVars w) (b.mapVars w)
  | .mul a b => .mul (a.mapVars w) (b.mapVars w)

def Term.liftVars (w : Fin n → Term m) : Fin (n+1) → Term (m+1) :=
  Fin.cases (.var 0) fun j => (w j).mapVars (fun k => .var k.succ)

section
variable {M : Type} [OfNat M 0] [OfNat M 1] [Add M] [Mul M]

theorem Term.mapVars_val (w : Fin n → Term m) (t : Term n) (e : Fin m → M) :
    (t.mapVars w).val e = t.val (fun i => (w i).val e) := by
  induction t <;> simp_all [Term.mapVars,Term.val]

private theorem Term.liftVars_val (w : Fin n → Term m) (x : M) (e : Fin m → M) :
    (fun i => (Term.liftVars w i).val (Fin.cases x e)) =
      Fin.cases x (fun i => (w i).val e) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [Term.liftVars,Fin.cases_succ,Term.mapVars_val,Term.val]
end

def Formula.mapVars (w : Fin n → Term m) : Formula n → Formula m
  | .eq a b => .eq (a.mapVars w) (b.mapVars w)
  | .less a b => .less (a.mapVars w) (b.mapVars w)
  | .neg a => .neg (a.mapVars w)
  | .conj a b => .conj (a.mapVars w) (b.mapVars w)
  | .exLt t a => .exLt (t.mapVars w) (a.mapVars (Term.liftVars w))

theorem Formula.mapVars_holds {M : Type} [OfNat M 0] [OfNat M 1] [Add M] [Mul M] [LT M]
    (w : Fin n → Term m) (a : Formula n) (e : Fin m → M) :
    (a.mapVars w).holds e ↔ a.holds (fun i => (w i).val e) := by
  induction a generalizing m with
  | eq a b => simp [Formula.mapVars,Formula.holds,Term.mapVars_val]
  | less a b => simp [Formula.mapVars,Formula.holds,Term.mapVars_val]
  | neg a ih => simp [Formula.mapVars,Formula.holds,ih]
  | conj a b ha hb => simp [Formula.mapVars,Formula.holds,ha,hb]
  | exLt t a ih =>
    simp only [Formula.mapVars,Formula.holds,Term.mapVars_val]
    apply exists_congr
    intro x
    exact and_congr_right (fun _ => (ih _ _).trans (by rw [Term.liftVars_val]))

inductive MacroFormula : Nat → Type where
  | atom (a : Formula n) : MacroFormula n
  | neg (a : MacroFormula n) : MacroFormula n
  | conj (a b : MacroFormula n) : MacroFormula n
  | exLt (t : Term n) (a : MacroFormula (n+1)) : MacroFormula n
  | call (a : MacroFormula k) (w : Fin k → Term n) : MacroFormula n

def MacroFormula.expand : MacroFormula n → Formula n
  | .atom a => a
  | .neg a => .neg a.expand
  | .conj a b => .conj a.expand b.expand
  | .exLt t a => .exLt t a.expand
  | .call a w => a.expand.mapVars w

def MacroFormula.holds {M : Type} [OfNat M 0] [OfNat M 1] [Add M] [Mul M] [LT M] :
    MacroFormula n → (Fin n → M) → Prop
  | .atom a, e => a.holds e
  | .neg a, e => ¬a.holds e
  | .conj a b, e => a.holds e ∧ b.holds e
  | .exLt t a, e => ∃ x < t.val e, a.holds (Fin.cases x e)
  | .call a w, e => a.holds (fun i => (w i).val e)

theorem MacroFormula.expand_holds {M : Type} [OfNat M 0] [OfNat M 1] [Add M] [Mul M] [LT M]
    (a : MacroFormula n) (e : Fin n → M) : a.expand.holds e ↔ a.holds e := by
  induction a with
  | atom a => rfl
  | neg a ih => simp [MacroFormula.expand,MacroFormula.holds,Formula.holds,ih]
  | conj a b ha hb => simp [MacroFormula.expand,MacroFormula.holds,Formula.holds,ha,hb]
  | exLt t a ih => simp [MacroFormula.expand,MacroFormula.holds,Formula.holds,ih]
  | call a w ih => exact (Formula.mapVars_holds w a.expand e).trans (ih _)

def MacroFormula.nodes : MacroFormula n → Nat
  | .atom _ => 1
  | .neg a => a.nodes + 1
  | .conj a b => a.nodes + b.nodes + 1
  | .exLt _ a => a.nodes + 1
  | .call a _ => a.nodes + 1

#print axioms MacroFormula.expand_holds
end ATPortableBounded
