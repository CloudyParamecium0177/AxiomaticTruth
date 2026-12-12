import PropSnd.Arithmetic.Value

/-! Paper II §5: the internal orbit given by a nonempty return word.
The presentation supplies the fixed-word append programs, the arity-free
word-length and state computations, and the PA-verified presentation laws.
There is no external finite-list iteration over the exponent. -/
namespace PropSnd.Hilbert.AutomatonNumerals
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open Code

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- A fixed standard PR program for iteration, with internal exponent and seed. -/
def orbitProgram (f : Program) : Program := .recN .arg (.call f .acc)

noncomputable def orbit (f : Program) (w n : V) : V :=
  (orbitProgram f).eval ⟪n,w⟫

instance orbitDef (f : Program) (w : V) :
    Language.DefinableFunction₁ ℒₒᵣ (orbit f w) := by unfold orbit; arith_def

@[simp] theorem orbit_zero (f : Program) (w : V) : orbit f w 0 = w := by
  simp [orbit, orbitProgram]

@[simp] theorem orbit_succ (f : Program) (w n : V) :
    orbit f w (n+1) = f.eval (orbit f w n) := by
  simp [orbit, orbitProgram, Program.acc]

/-- A return word acts on every prefix via the same transition map.
This turns the single automaton equation at q into the orbit step law. -/
theorem return_law (append state transition : Program) (q : V)
    (scanAppend : ∀ x : V, state.eval (append.eval x) = transition.eval (state.eval x))
    (fixed : transition.eval q = q) :
    ∀ x : V, state.eval x = q → state.eval (append.eval x) = q := by
  intro x hx
  rw [scanAppend, hx, fixed]

/-- The acceptance check factors through the fixed accepting state q:
append by the return word maps every code at state q again to q. -/
theorem at_return_state (append state : Program) (w q : V)
    (start : state.eval w = q)
    (returning : ∀ x : V, state.eval x = q → state.eval (append.eval x) = q) (i : V) :
    state.eval (orbit append w i) = q := by
  induction i using paInd
  · arith_def
  case z => simpa
  case step i hi => simpa using returning _ hi

theorem orbit_length (append state wordLen : Program) (w q d : V)
    (start : state.eval w = q)
    (returning : ∀ x : V, state.eval x = q → state.eval (append.eval x) = q)
    (lengthStep : ∀ x : V, state.eval x = q → wordLen.eval (append.eval x) = wordLen.eval x + d)
    (i : V) : wordLen.eval (orbit append w i) = wordLen.eval w + i*d := by
  induction i using paInd
  · arith_def
  case z => simp
  case step i hi =>
    rw [orbit_succ, lengthStep _ (at_return_state append state w q start returning i), hi]
    rw [add_mul, one_mul, add_assoc]

/-- Term codes agree with literal iteration of the fixed term context,
not merely pointwise agreement of the arithmetic values. -/
theorem literal_terms (append state term context : Program) (w q : V)
    (start : state.eval w = q)
    (returning : ∀ x : V, state.eval x = q → state.eval (append.eval x) = q)
    (termStep : ∀ x : V, state.eval x = q →
      term.eval (append.eval x) = context.eval (term.eval x)) (i : V) :
    term.eval (orbit append w i) = orbit context (term.eval w) i := by
  induction i using paInd
  · arith_def
  case z => simp
  case step i hi =>
    rw [orbit_succ, orbit_succ, termStep _ (at_return_state append state w q start returning i), hi]

/-- Distinct codes on the accepted orbit have distinct model values.
Only the same designated-term function at a given value is used. -/
theorem distinct_designated_values (append state wordLen term : Program) (designated : V → V) (w q d : V)
    (start : state.eval w = q)
    (returning : ∀ x : V, state.eval x = q → state.eval (append.eval x) = q)
    (lengthStep : ∀ x : V, state.eval x = q → wordLen.eval (append.eval x) = wordLen.eval x + d)
    (nonempty : 0 < d)
    (inj : ∀ x y : V, state.eval x = q → state.eval y = q → term.eval x = term.eval y → x = y)
    (des : ∀ x : V, state.eval x = q →
      designated (value (term.eval x)) = term.eval x) :
    Function.Injective (fun i : V => value (term.eval (orbit append w i))) := by
  intro i j hij
  have hi := at_return_state append state w q start returning i
  have hj := at_return_state append state w q start returning j
  have he := inj _ _ hi hj ((des _ hi).symm.trans ((congrArg designated hij).trans (des _ hj)))
  have hl := congrArg wordLen.eval he
  rw [orbit_length append state wordLen w q d start returning lengthStep,
    orbit_length append state wordLen w q d start returning lengthStep] at hl
  exact (mul_right_cancel₀ nonempty.ne') (add_left_cancel hl)

/-- The fixed context yields a uniformly designated family of closed terms.
The accepting state need not be the only accepting state. -/
theorem designated_orbit (append state wordLen term context : Program)
    (designated : V → V) (w q d : V)
    (start : state.eval w = q)
    (returning : ∀ x : V, state.eval x = q → state.eval (append.eval x) = q)
    (lengthStep : ∀ x : V, state.eval x = q → wordLen.eval (append.eval x) = wordLen.eval x + d)
    (termStep : ∀ x : V, state.eval x = q → term.eval (append.eval x) = context.eval (term.eval x))
    (nonempty : 0 < d)
    (closed : ∀ x : V, state.eval x = q → ClosedTerm (term.eval x))
    (inj : ∀ x y : V, state.eval x = q → state.eval y = q → term.eval x = term.eval y → x = y)
    (des : ∀ x : V, state.eval x = q → designated (value (term.eval x)) = term.eval x) :
    let c := orbit context (term.eval w)
    (∀ i, ClosedTerm (c i) ∧ designated (value (c i)) = c i) ∧
       Function.Injective (fun i => value (c i)) := by
  have eq (i : V) := literal_terms append state term context w q start returning termStep i
  constructor
  · intro i
    rw [← eq i]
    have hi := at_return_state append state w q start returning i
    exact ⟨closed _ hi, des _ hi⟩
  · intro i j h
    have hi := distinct_designated_values append state wordLen term designated w q d start
      returning lengthStep nonempty inj des
    apply hi
    simpa only [eq i, eq j] using h

end PropSnd.Hilbert.AutomatonNumerals
