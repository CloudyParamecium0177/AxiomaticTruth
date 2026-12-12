import PropSnd.Syntax

/-!
Arithmetic codes for the unary terms used in the selector. Zero has code
0, variable x has code 4x+2, and a successor pushes a low bit 1. The
decoder only needs to remove this bit and inspect the variable tag.
Addition and multiplication in arbitrary input sentences are immaterial
to this term calculation and are outside this partial encoding.
-/
namespace PropSnd.Coding

def push (c : Nat) : Nat := c + c + 1
def varCode (x : Nat) : Nat := (x + x) + (x + x) + 2

def shiftCode : Nat → Nat → Nat
  | 0, c => c
  | s + 1, c => push (shiftCode s c)

def numCode (a : Nat) : Nat := shiftCode a 0

def encode? : Syntax.Term → Option Nat
  | .zero => some 0
  | .var x => some (varCode x)
  | .succ t => (encode? t).map push
  | .add _ _ => none
  | .mul _ _ => none

theorem encode_num (a : Nat) : encode? (Syntax.num a) = some (numCode a) := by
  induction a with
  | zero => rfl
  | succ a ih => simp [Syntax.num, encode?, ih, numCode, shiftCode]

theorem encode_shift_var (x s : Nat) :
    encode? (Syntax.succN s (.var x)) = some (shiftCode s (varCode x)) := by
  induction s with
  | zero => rfl
  | succ s ih => simp [Syntax.succN, encode?, ih, shiftCode]

theorem numCode_formula (s c : Nat) : shiftCode s c + 1 = 2 ^ s * (c + 1) := by
  induction s with
  | zero => simp [shiftCode]
  | succ s ih =>
    calc
      shiftCode (s + 1) c + 1 = (shiftCode s c + 1) + (shiftCode s c + 1) := by
        simp only [shiftCode, push]
        omega
      _ = (2 ^ s * (c + 1)) + (2 ^ s * (c + 1)) := congrArg (fun n => n + n) ih
      _ = (2 ^ s * (c + 1)) * 2 := by omega
      _ = 2 ^ (s + 1) * (c + 1) := by rw [Nat.pow_succ]; ac_rfl

/- At depth zero a variable may still be replaced. At successor depth the
odd tag is removed by division and restored after the recursive call. -/
def replaceFuel (x r : Nat) : Nat → Nat → Nat
  | 0, c => if c = varCode x then r else c
  | n + 1, c =>
    if c = varCode x then r
    else if c % 2 = 1 then push (replaceFuel x r n (c / 2))
    else c

theorem push_ne_var (c x : Nat) : push c ≠ varCode x := by
  simp only [push, varCode]
  omega

theorem push_low_bit (c : Nat) : push c % 2 = 1 := by
  simp only [push]
  omega

theorem push_pop (c : Nat) : push c / 2 = c := by
  simp only [push]
  omega

theorem replace_var (x r n : Nat) : replaceFuel x r n (varCode x) = r := by
  cases n <;> simp [replaceFuel]

theorem replace_push (x r n c : Nat) :
    replaceFuel x r (n + 1) (push c) = push (replaceFuel x r n c) := by
  simp [replaceFuel, push_ne_var, push_low_bit, push_pop]

theorem replace_below_shift (x r c d s n : Nat)
    (leaf : ∀ f, replaceFuel x r f c = d) (h : s ≤ n) :
    replaceFuel x r n (shiftCode s c) = shiftCode s d := by
  induction s generalizing n with
  | zero => exact leaf n
  | succ s ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hn : s ≤ n := by omega
      simpa only [shiftCode, replace_push] using congrArg push (ih n hn)

theorem replace_shift (x r s n : Nat) (h : s ≤ n) :
    replaceFuel x r n (shiftCode s (varCode x)) = shiftCode s r :=
  replace_below_shift x r (varCode x) r s n (replace_var x r) h

theorem replace_zero (x r n : Nat) : replaceFuel x r n 0 = 0 := by
  have hv : 0 ≠ varCode x := by
    simp only [varCode]
    omega
  cases n <;> simp [replaceFuel, hv]

theorem shift_add (s a c : Nat) :
    shiftCode s (shiftCode a c) = shiftCode (s + a) c := by
  induction s with
  | zero => simp [shiftCode]
  | succ s ih => simpa only [Nat.succ_add, shiftCode] using congrArg push ih

theorem depth_le_code (s c : Nat) : s ≤ shiftCode s c := by
  induction s with
  | zero => exact Nat.zero_le _
  | succ s ih =>
    simp only [shiftCode, push]
    omega

/-- The code itself bounds the number of unary constructors to inspect. -/
def substituteCode (x r c : Nat) : Nat := replaceFuel x r c c

theorem substituteCode_marker (x a s : Nat) :
    substituteCode x (numCode a) (shiftCode s (varCode x)) = numCode (s + a) := by
  unfold substituteCode
  rw [replace_shift _ _ _ _ (depth_le_code _ _)]
  exact shift_add s a 0

theorem substituteCode_numeral (x r j : Nat) :
    substituteCode x r (numCode j) = numCode j :=
  replace_below_shift x r 0 0 j (numCode j) (replace_zero x r) (depth_le_code j 0)

/-- Agreement with the substitution actually used on the selector syntax. -/
theorem marker_agrees_with_syntax (x a s : Nat) :
    encode? (Syntax.substTerm x a (Syntax.succN s (.var x))) =
      some (substituteCode x (numCode a) (shiftCode s (varCode x))) := by
  rw [Syntax.substTerm_shift, encode_num, substituteCode_marker]

/-!
The next theorem uses only induction for syntactic equations of arithmetic
with two parameters in a primitive-recursive definitional extension.
Consequently its induction hypothesis cannot range over an externally
chosen truth predicate or over arbitrary subsets of the model. The local
equations below describe a push, a substitution at a variable, and a
substitution through a single push. Their concrete implementations have
been verified above.
-/
namespace Internal

structure Operations (A : Type u) where
  zero : A
  succ : A → A
  add : A → A → A
  shift : A → A → A
  replace : A → A → A → A → A

def Operations.push {A : Type u} (m : Operations A) (c : A) : A :=
  m.succ (m.add c c)

def Operations.variableCode {A : Type u} (m : Operations A) (x : A) : A :=
  m.add (m.add (m.add x x) (m.add x x)) (m.succ (m.succ m.zero))

structure Equations {A : Type u} (m : Operations A) : Prop where
  zero_add : ∀ a, m.add m.zero a = a
  succ_add : ∀ n a, m.add (m.succ n) a = m.succ (m.add n a)
  shift_zero : ∀ c, m.shift m.zero c = c
  shift_succ : ∀ n c, m.shift (m.succ n) c = m.push (m.shift n c)
  replace_zero_var : ∀ x r, m.replace x r m.zero (m.variableCode x) = r
  replace_succ_push : ∀ x r n c, m.replace x r (m.succ n) (m.push c) =
    m.push (m.replace x r n c)

inductive Expr where
  | cursor | number | variableIndex | zero
  | succ (t : Expr)
  | add (l r : Expr)
  | shift (n c : Expr)
  | replace (x r n c : Expr)

def eval {A : Type u} (m : Operations A) (k a x : A) : Expr → A
  | .cursor => k
  | .number => a
  | .variableIndex => x
  | .zero => m.zero
  | .succ t => m.succ (eval m k a x t)
  | .add l r => m.add (eval m k a x l) (eval m k a x r)
  | .shift n c => m.shift (eval m k a x n) (eval m k a x c)
  | .replace v r n c => m.replace (eval m k a x v) (eval m k a x r)
      (eval m k a x n) (eval m k a x c)

def EquationInduction {A : Type u} (m : Operations A) : Prop :=
  ∀ (l r : Expr) (a x : A),
    eval m m.zero a x l = eval m m.zero a x r →
    (∀ k, eval m k a x l = eval m k a x r →
      eval m (m.succ k) a x l = eval m (m.succ k) a x r) →
    ∀ k, eval m k a x l = eval m k a x r

private def variableExpr : Expr :=
  .add (.add (.add .variableIndex .variableIndex) (.add .variableIndex .variableIndex))
    (.succ (.succ .zero))

/-- Arithmetic transfer at arbitrary elements of the underlying number
domain. The fuel here is exactly the depth s. -/
theorem substituted_marker {A : Type u} (m : Operations A) (e : Equations m)
    (ind : EquationInduction m) (s a x : A) :
    m.replace x (m.shift a m.zero) s (m.shift s (m.variableCode x)) =
      m.shift (m.add s a) m.zero := by
  refine ind (.replace .variableIndex (.shift .number .zero) .cursor
    (.shift .cursor variableExpr)) (.shift (.add .cursor .number) .zero) a x ?_ ?_ s
  · change m.replace x (m.shift a m.zero) m.zero (m.shift m.zero (m.variableCode x)) =
      m.shift (m.add m.zero a) m.zero
    rw [e.shift_zero, e.replace_zero_var, e.zero_add]
  · intro k ih
    change m.replace x (m.shift a m.zero) k (m.shift k (m.variableCode x)) =
      m.shift (m.add k a) m.zero at ih
    change m.replace x (m.shift a m.zero) (m.succ k)
        (m.shift (m.succ k) (m.variableCode x)) =
      m.shift (m.add (m.succ k) a) m.zero
    simp only [e.shift_succ, e.replace_succ_push, e.succ_add, ih]

def natOperations : Operations Nat where
  zero := 0
  succ := Nat.succ
  add := Nat.add
  shift := shiftCode
  replace := replaceFuel

theorem natEquations : Equations natOperations where
  zero_add := Nat.zero_add
  succ_add := Nat.succ_add
  shift_zero := fun _ => rfl
  shift_succ := fun _ _ => rfl
  replace_zero_var := fun x r => replace_var x r 0
  replace_succ_push := replace_push

theorem natEquationInduction : EquationInduction natOperations := by
  intro l r a x h0 hs k
  induction k with
  | zero => exact h0
  | succ k ih => exact hs k ih

end Internal
end PropSnd.Coding
