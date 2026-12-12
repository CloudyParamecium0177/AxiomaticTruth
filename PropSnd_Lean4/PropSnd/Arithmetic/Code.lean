import PropSnd.Arithmetic.Induction
import PropSnd.Sequent

namespace PropSnd.Arithmetic
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

namespace Code
noncomputable section

def variableTerm (v : V) := v*4+1
def succ (t : V) := t*4+2
def add (t u : V) := ⟪t,u⟫*4+3
def mul (t u : V) := ⟪t,u⟫*4+4
def eqn (t u : V) := ⟪t,u⟫*4
def neg (p : V) := p*4+1
def and (p q : V) := ⟪p,q⟫*4+2
def allQ (v p : V) := ⟪v,p⟫*4+3
def conn : Sequent.Connectives V := ⟨neg, and⟩
abbrev imp : V → V → V := conn.imp
abbrev or : V → V → V := conn.or
abbrev iffCode : V → V → V := conn.iff
def exQ (v p : V) := neg (allQ v (neg p))

def shift (s t : V) := (Program.recN .arg (Program.succTerm Program.acc)).eval ⟪s,t⟫
def num (a : V) := shift a 0
def z (b j : V) := eqn (num j) (num b)
def replaceTerm (x r t : V) :=
  (Program.replaceTerm (.fst .arg) (.fst (.snd .arg)) (.snd (.snd .arg))).eval ⟪x,⟪r,t⟫⟫
def replace (x r f : V) :=
  (Program.replace (.fst .arg) (.fst (.snd .arg)) (.snd (.snd .arg))).eval ⟪x,⟪r,f⟫⟫

/-- For named variables this is the syntactic closedness test: replacement of
a free occurrence changes its variable tag to the zero tag. The quantifiers
in this definition range over numbers. r is a replacement term code. -/
def Sent (f : V) := ∀ x r : V, replace x r f = f

end
end Code

@[simp] theorem Program.eval_constant (n : Nat) (x : V) : (Program.constant n).eval x = (n : V) := by
  induction n <;> simp [Program.constant, *]

namespace Code
open Program
@[simp] theorem interpretShift (n t : Program) (x : V) :
    (Program.shift n t).eval x = Code.shift (n.eval x) (t.eval x) := rfl

@[simp] theorem shift_zero (t : V) : Code.shift 0 t = t := by simp [Code.shift]
@[simp] theorem shift_succ (n t : V) : Code.shift (n+1) t = Code.succ (Code.shift n t) := by
  unfold Code.shift
  rw [eval_rec_succ]
  simp [acc, succTerm, tag, Code.succ]

theorem shift_numeral (s a : V) : Code.shift s (Code.num a) = Code.num (s+a) := by
  induction s using paInd
  · unfold Code.num Code.shift; arith_def
  case z => simp
  case step s ih => simpa [Code.num, add_right_comm] using congrArg Code.succ ih

end Code
end PropSnd.Arithmetic
