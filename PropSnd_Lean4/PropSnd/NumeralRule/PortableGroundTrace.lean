import PropSnd.NumeralRule.PortablePredBoundedInduction

/-! Finite arithmetic certificates over the shared native constructor codes.
Each table stores 0 for absent nodes and the output plus one for present
nodes, indexed by the actual pair (depth,input). A leaf is either a bound
slot or a nullary arithmetic function. There is no free-name leaf. -/
namespace ATPortableBounded.GroundTrace
noncomputable section
open Classical
variable {A : Type} [OfNat A 0] [OfNat A 1] [Add A] [Mul A] [LT A]

def pair (x y : A) : A := if x < y then y*y+x else x*x+x+y

def node (j x : A) : A := pair j x + 1
def vec (x y : A) : A := node x (node y 0)
def bv (i : A) : A := node 0 i
def cst (f : A) : A := node (1+1) (pair 0 (pair f 0))
def bin (f x y : A) : A := node (1+1) (pair (1+1) (pair f (vec x y)))
def atom (s r x y : A) : A := node s (pair (1+1) (pair r (vec x y)))
def prop (s : A) : A := node (1+1+s) 0
def bool (s x y : A) : A := node ((1+1)+(1+1)+s) (pair x y)
def quant (s p : A) : A := node ((1+1)+(1+1)+(1+1)+s) p
def bit (s : A) : Prop := s = 0 ∨ s = 1

structure Table (A : Type) where
  bound : A
  c : A
  d : A

def Table.seen (R : Table A) (k x y : A) : Prop :=
  let i := pair k x
  i < R.bound ∧ y+1 < (i+1)*R.d+1 ∧
    ∃ q, q < R.c+1 ∧ R.c = q*((i+1)*R.d+1)+(y+1)

def ValueRow (T : Table A) (x v : A) : Prop :=
  (x = cst 0 ∧ v = 0) ∨ (x = cst 1 ∧ v = 1) ∨
  ∃ t u a b, T.seen 0 t a ∧ T.seen 0 u b ∧
    ((x = bin 0 t u ∧ v = a+b) ∨ (x = bin 1 t u ∧ v = a*b))

def Eval (t a : A) : Prop :=
  ∃ T : Table A, T.seen 0 t a ∧ ∀ x v, T.seen 0 x v → ValueRow T x v

/-- With no replacement we compute the NNF dual. With a replacement
we substitute for the outermost slot, preserving all Boolean signs. -/
def sign (r : Option A) (s u : A) : Prop :=
  match r with
  | none => (s = 0 ∧ u = 1) ∨ (s = 1 ∧ u = 0)
  | some _ => bit s ∧ u = s

def TermRow (r : Option A) (T : Table A) (k x y : A) : Prop :=
  (∃ i, i < k ∧ x = bv i ∧ y = bv i) ∨
  (r = some y ∧ x = bv k) ∨
  (∃ f, bit f ∧ x = cst f ∧ y = cst f) ∨
  ∃ f t u a b, bit f ∧ T.seen k t a ∧ T.seen k u b ∧
    x = bin f t u ∧ y = bin f a b

def FormulaRow (r : Option A) (T F : Table A) (k x y : A) : Prop :=
  (∃ s u j a b c d, sign r s u ∧ bit j ∧ T.seen k a c ∧ T.seen k b d ∧
    x = atom s j a b ∧ y = atom u j c d) ∨
  (∃ s u, sign r s u ∧ x = prop s ∧ y = prop u) ∨
  (∃ s u a b c d, sign r s u ∧ F.seen k a c ∧ F.seen k b d ∧
    x = bool s a b ∧ y = bool u c d) ∨
  ∃ s u a c, sign r s u ∧ F.seen (k+1) a c ∧ x = quant s a ∧ y = quant u c

def Computes (r : Option A) (k x y : A) : Prop :=
  ∃ T F : Table A, F.seen k x y ∧
    (∀ i t u, T.seen i t u → TermRow r T i t u) ∧
    (∀ i p q, F.seen i p q → FormulaRow r T F i p q)

structure Reading (S : A → Prop) : Prop where
  eqn : ∀ t u a b, Eval t a → Eval u b → (S (atom 0 0 t u) ↔ a = b)
  neg : ∀ p q, Computes none 0 p q → (S q ↔ ¬S p)
  conj : ∀ p q a b, Computes none 0 p a → Computes none 0 q b →
    (S (bool 0 p q) ↔ S p ∧ S q)
  all : ∀ p q, Computes none 1 p q → ∀ f g : A → A,
    (∀ a, Eval (f a) a ∧ Computes (some (f a)) 0 p (g a)) →
    (S (quant 0 p) ↔ ∀ a, S (g a))
  induction : PredBoundedInduction S

end
end ATPortableBounded.GroundTrace
