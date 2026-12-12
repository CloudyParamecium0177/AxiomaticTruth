import PropSnd.Arithmetic.Program

namespace PropSnd.Arithmetic.Program

def constant : Nat → Program
  | 0 => .zero
  | n+1 => .plus (constant n) .one

/-- Argument of a recursion step is ⟪counter, ⟪accumulator, parameter⟫⟫. -/
def k : Program := .fst .arg
def acc : Program := .fst (.snd .arg)
def par : Program := .snd (.snd .arg)

def loop (n param base step : Program) : Program := .call (.recN base step) (.pair n param)

/-- Build exactly n entries, in increasing order, by primitive recursion. -/
def table (step n param : Program) : Program := loop n param .zero (.snoc acc step)

/-- Course-of-values recursion. step may read earlier entries of acc. -/
def byCode (step n param : Program) : Program :=
  .entry (table step (.plus n .one) param) n

def factor : Program := loop .arg .zero .one (.times (.plus k .one) acc)

-- Terms: 0; 4v+1 (variable), 4t+2 (successor),
-- 4⟪t,u⟫+3 (addition), 4⟪t,u⟫+4 (multiplication).
-- Formulas: quotient/remainder by 4 selects =, ¬, ∧ or ∀.
def tag (i : Nat) (p : Program) := plus (times p (constant 4)) (constant i)
def varTerm (v : Program) := tag 1 v
def succTerm (t : Program) := tag 2 t
def addTerm (t u : Program) := tag 3 (.pair t u)
def mulTerm (t u : Program) := tag 4 (.pair t u)
def eqn (t u : Program) := tag 0 (.pair t u)
def neg (p : Program) := tag 1 p
def conj (p q : Program) := tag 2 (.pair p q)
def allQ (v p : Program) := tag 3 (.pair v p)
def disj (p q : Program) := neg (conj (neg p) (neg q))
def imp (p q : Program) := neg (conj p (neg q))
def iffCode (p q : Program) := conj (imp p q) (imp q p)
def exQ (v p : Program) := neg (allQ v (neg p))

def shift (n t : Program) := loop n t .arg (succTerm acc)
def num (n : Program) := shift n .zero

/-- Generic numeral substitution. The replacement in these programs is
a term code; all calls across truth quantifiers insert a closed numeral. -/
def replaceTermStep : Program :=
  let u := minus k one
  let payload := quot u (constant 4)
  let kind := modulo u (constant 4)
  let l := entry acc (fst payload)
  let r := entry acc (snd payload)
  condEq k zero zero <| condEq kind zero
    (condEq payload (fst par) (snd par) k) <|
    condEq kind one (succTerm (entry acc payload)) <|
    condEq kind (constant 2) (addTerm l r) (mulTerm l r)

def replaceTerm (x r t : Program) := byCode replaceTermStep t (pair x r)

def replaceStep : Program :=
  let payload := quot k (constant 4)
  let kind := modulo k (constant 4)
  let l := fst payload
  let r := snd payload
  condEq kind zero (eqn (replaceTerm (fst par) (snd par) l)
                         (replaceTerm (fst par) (snd par) r)) <|
    condEq kind one (neg (entry acc payload)) <|
    condEq kind (constant 2) (conj (entry acc l) (entry acc r))
      (condEq l (fst par) k (allQ l (entry acc r)))

def replace (x r f : Program) := byCode replaceStep f (pair x r)

def marker (p j : Program) := eqn (num j) (num p)
def window (b : Program) := plus (plus b (.call factor b)) one
def anchors (b : Program) := conj (marker b b) (neg (marker b (plus b (.call factor b))))

/-- Nonempty folds start with row zero, without a padding connective.
The parameter contains the bound, the *term* in the open position and i. -/
def guardEdge (p t i j : Program) :=
  iffCode (eqn (shift j t) (num p)) (marker p (plus j i))

def guardN (p t i n : Program) :=
  let edge := guardEdge (fst par) (fst (snd par)) (snd (snd par)) k
  loop n (pair p (pair t i)) (imp (eqn zero zero) (eqn zero zero))
    (condEq k zero edge (conj acc edge))

def row (s t i : Program) :=
  conj (guardN (length s) t i (window (length s))) (entry s i)

def matrixN (s t n : Program) :=
  let next := row (fst par) (snd par) k
  loop n (pair s t) (neg (eqn zero zero)) (condEq k zero next (disj acc next))

def matrix (s t : Program) := matrixN s t (length s)
def bound (t b : Program) :=
  exQ one (eqn (addTerm t (succTerm (varTerm one))) (num b))

def selector (s : Program) :=
  condEq (length s) zero (neg (eqn zero zero))
    (exQ zero (conj (bound (varTerm zero) (length s)) (matrix s (varTerm zero))))

def theta (s a : Program) :=
  imp (anchors (length s)) (iffCode (replace zero (num a) (matrix s (varTerm zero))) (entry s a))

end PropSnd.Arithmetic.Program
