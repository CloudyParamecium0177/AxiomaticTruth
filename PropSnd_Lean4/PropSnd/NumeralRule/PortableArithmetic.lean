import PropSnd.NumeralRule.PortableReading
import Mathlib.Data.Set.Countable

/-! A raw carrier interface for a PA model with one marked reading.
The finite trees here index only the external arithmetic induction
scheme. They are not the internal formulas read by the predicate. -/
namespace ATPortableBounded.GroundTrace

inductive PureTerm (n : Nat) where
  | bvar (i : Fin n)
  | fvar (i : Nat)
  | zero
  | one
  | add (a b : PureTerm n)
  | mul (a b : PureTerm n)

inductive PureFormula : Nat → Type where
  | verum : PureFormula n
  | falsum : PureFormula n
  | eq (a b : PureTerm n) : PureFormula n
  | less (a b : PureTerm n) : PureFormula n
  | neg (p : PureFormula n) : PureFormula n
  | conj (p q : PureFormula n) : PureFormula n
  | disj (p q : PureFormula n) : PureFormula n
  | all (p : PureFormula (n+1)) : PureFormula n
  | exs (p : PureFormula (n+1)) : PureFormula n

variable {A : Type} [OfNat A 0] [OfNat A 1] [Add A] [Mul A] [LT A]

def PureTerm.val : PureTerm n → (Fin n → A) → (Nat → A) → A
  | .bvar i, e, _ => e i
  | .fvar i, _, v => v i
  | .zero, _, _ => 0
  | .one, _, _ => 1
  | .add a b, e, v => a.val e v + b.val e v
  | .mul a b, e, v => a.val e v * b.val e v

def PureFormula.holds : PureFormula n → (Fin n → A) → (Nat → A) → Prop
  | .verum, _, _ => True
  | .falsum, _, _ => False
  | .eq a b, e, v => a.val e v = b.val e v
  | .less a b, e, v => a.val e v < b.val e v
  | .neg p, e, v => ¬p.holds e v
  | .conj p q, e, v => p.holds e v ∧ q.holds e v
  | .disj p q, e, v => p.holds e v ∨ q.holds e v
  | .all p, e, v => ∀ x : A, p.holds (Fin.cases x e) v
  | .exs p, e, v => ∃ x : A, p.holds (Fin.cases x e) v

structure RawPA (A : Type) [OfNat A 0] [OfNat A 1] [Add A] [Mul A] [LT A] [NatCast A] : Prop where
  castZero : ((0 : Nat) : A) = 0
  castSucc : ∀ n : Nat, ((n+1 : Nat) : A) = (n : A) + 1
  addZero : ∀ x : A, x + 0 = x
  addAssoc : ∀ x y z : A, (x+y)+z = x+(y+z)
  addComm : ∀ x y : A, x+y = y+x
  addEqOfLt : ∀ x y : A, x < y → ∃ z : A, x+z = y
  zeroLe : ∀ x : A, ¬x < 0
  zeroLtOne : (0 : A) < 1
  oneLeOfZeroLt : ∀ x : A, 0 < x → ¬x < 1
  addLtAdd : ∀ x y z : A, x < y → x+z < y+z
  mulZero : ∀ x : A, x*0 = 0
  mulOne : ∀ x : A, x*1 = x
  mulAssoc : ∀ x y z : A, (x*y)*z = x*(y*z)
  mulComm : ∀ x y : A, x*y = y*x
  mulLtMul : ∀ x y z : A, x < y ∧ 0 < z → x*z < y*z
  distr : ∀ x y z : A, x*(y+z) = x*y+x*z
  ltIrrefl : ∀ x : A, ¬x < x
  ltTrans : ∀ x y z : A, x < y ∧ y < z → x < z
  ltTri : ∀ x y : A, x < y ∨ x = y ∨ y < x
  induction : ∀ (p : PureFormula 1) (v : Nat → A),
    p.holds (fun _ => 0) v →
    (∀ x, p.holds (fun _ => x) v → p.holds (fun _ => x+1) v) →
    ∀ x, p.holds (fun _ => x) v

/-- The same numerical carrier, truth reader and distinguished input
satisfy the two sets of conditions, with no hidden coding parameters. -/
def Source : Prop :=
  ∃ (M : Type) (_ : OfNat M 0) (_ : OfNat M 1) (_ : Add M) (_ : Mul M)
    (_ : LT M) (_ : NatCast M) (_ : Countable M) (S : M → Prop) (b : M),
    RawPA M ∧ Marked S b

end ATPortableBounded.GroundTrace
