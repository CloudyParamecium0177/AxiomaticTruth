/-! Portable first-order bounded arithmetic trees. This file is identical
in both toolchains. Use Fin.cases, not a numeric proof or formula coding,
to extend the de Bruijn environment. -/
namespace ATPortableBounded

inductive Term (n : Nat)
  | var (i : Fin n)
  | zero
  | one
  | add (a b : Term n)
  | mul (a b : Term n)

inductive Formula : Nat → Type
  | eq (a b : Term n) : Formula n
  | less (a b : Term n) : Formula n
  | neg (a : Formula n) : Formula n
  | conj (a b : Formula n) : Formula n
  | exLt (t : Term n) (a : Formula (n+1)) : Formula n

def Term.val {M : Type} [OfNat M 0] [OfNat M 1] [Add M] [Mul M] :
    Term n → (Fin n → M) → M
  | .var i, e => e i
  | .zero, _ => 0
  | .one, _ => 1
  | .add a b, e => a.val e + b.val e
  | .mul a b, e => a.val e * b.val e

def Formula.holds {M : Type} [OfNat M 0] [OfNat M 1] [Add M] [Mul M] [LT M] :
    Formula n → (Fin n → M) → Prop
  | .eq a b, e => a.val e = b.val e
  | .less a b, e => a.val e < b.val e
  | .neg a, e => ¬a.holds e
  | .conj a b, e => a.holds e ∧ b.holds e
  | .exLt t a, e => ∃ x < t.val e, a.holds (Fin.cases x e)

end ATPortableBounded
