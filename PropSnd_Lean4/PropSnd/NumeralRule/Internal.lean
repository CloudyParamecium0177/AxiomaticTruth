import PropSnd.NumeralRule.StandardLevels
import PropSnd.Witness.Generator
import PropSnd.Arithmetic.PrimitiveRecursive

/-! # A uniform formula-code program for the finite numeral rule

Variable 0 is the queried sentence code and variable 1 the matrix code. `K`
is inserted as a numeral. Each next template is the disjunction of its predecessor
and `∃m (terminal(K,w,m) ∧ ∀u (inRange(m,u) → previous(K,u)))`. The inner
universal binds variable 0 again. `inRange` says that `u` is the code of a numeral
instance of `m`, with quantification over the entire model. -/

namespace PropSnd.NumeralRule.Internal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness Code

/-- Contains the checker for the terminal implication at every level. -/
def terminal (base : Semisentence ℒₒᵣ 2) : Semisentence ℒₒᵣ 3 :=
  “k w m. !sentenceDef w ∧ !matrixTest m ∧ ∃ v, !terminalGraph v m w ∧ !base k v”

def inRange : Semisentence ℒₒᵣ 2 := “m u. ∃ x, !instanceGraph u m x”

private def slots (k : Program) : Fin 3 → Program :=
  ![Program.num k, Program.varTerm .zero, Program.varTerm .one]
private def rangeSlots : Fin 2 → Program := ![Program.varTerm .one, Program.varTerm .zero]
private def firstSlots : Fin 2 → Program := ![Program.num .arg, Program.varTerm .zero]

def nextProgram (base : Semisentence ℒₒᵣ 2) : Program :=
  let a := qfP 3 (slots Program.par) (terminal base)
  let b := qfP 3 rangeSlots inRange
  .disj Program.acc (.exQ .one (.conj a (.allQ .zero (.imp b Program.acc))))

def templateProgram (base : Semisentence ℒₒᵣ 2) : Program :=
  .recN (qfP 3 firstSlots (stage base 0)) (nextProgram base)

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable def template (base : Semisentence ℒₒᵣ 2) (n k : V) : V :=
  (templateProgram base).eval ⟪n,k⟫

private theorem slots_eq (k : Program) (v : V) : (fun i => (slots k i).eval v) =
    ![num (k.eval v), variableTerm 0, variableTerm 1] := by
  funext i; match i with
  | ⟨0, _⟩ => simp [slots]
  | ⟨1, _⟩ => simp [slots]
  | ⟨2, _⟩ => simp [slots]

private theorem rangeSlots_eq (v : V) : (fun i => (rangeSlots i).eval v) =
    ![variableTerm 1, variableTerm 0] := by
  funext i; match i with
  | ⟨0, _⟩ => simp [rangeSlots]
  | ⟨1, _⟩ => simp [rangeSlots]

private theorem firstSlots_eq (v : V) : (fun i => (firstSlots i).eval v) =
    ![num v, variableTerm 0] := by
  funext i; match i with
  | ⟨0, _⟩ => simp [firstSlots]
  | ⟨1, _⟩ => simp [firstSlots]

theorem template_zero (base : Semisentence ℒₒᵣ 2) (k : V) :
    template base 0 k = qf 3 ![num k, variableTerm 0] (stage base 0) := by
  simp [template, templateProgram, eval_qfP, firstSlots_eq]

noncomputable def critical (base : Semisentence ℒₒᵣ 2) (k prev : V) : V :=
  exQ 1 (Code.and (qf 3 ![num k, variableTerm 0, variableTerm 1] (terminal base))
    (allQ 0 (imp (qf 3 ![variableTerm 1, variableTerm 0] inRange) prev)))

theorem template_succ (base : Semisentence ℒₒᵣ 2) (n k : V) :
    template base (n+1) k = Code.or (template base n k) (critical base k (template base n k)) := by
  unfold template templateProgram
  rw [Program.eval_rec_succ]
  simp [nextProgram, critical, eval_qfP, slots_eq, rangeSlots_eq, Program.acc, Program.par]

private theorem fixed₁ {n : ℕ} (φ : Semisentence ℒₒᵣ n) (a : Fin n → V) (z r : V)
    (h : ∀ i, replaceTerm z r (a i) = a i) : replace z r (qf 3 a φ) = qf 3 a φ :=
  replace_qf_fixed h φ

private theorem only_first (base : Semisentence ℒₒᵣ 2) (k : V) :
    Only 0 (template base 0 k) := by
  rw [template_zero]; intro z r hz; apply fixed₁; intro i
  match i with
  | ⟨0, _⟩ => simp
  | ⟨1, _⟩ => simp [Ne.symm hz]

theorem only_critical (base : Semisentence ℒₒᵣ 2) (k prev : V) (hp : Only 0 prev) :
    Only 0 (critical base k prev) := by
  intro z r hz
  unfold critical exQ
  simp only [Code.sub_neg, sub_allQ]
  split
  · rfl
  · next h1 =>
    rw [sub_and, sub_allQ, if_neg (Ne.symm hz), sub_imp, hp z r hz]
    have ha : replace z r (qf 3 ![num k, variableTerm 0, variableTerm 1] (terminal base)) =
        qf 3 ![num k, variableTerm 0, variableTerm 1] (terminal base) := by
      apply fixed₁; intro i; match i with
      | ⟨0, _⟩ => simp
      | ⟨1, _⟩ => simp [Ne.symm hz]
      | ⟨2, _⟩ => simp [h1]
    have hb : replace z r (qf 3 ![variableTerm 1, variableTerm 0] inRange) =
        qf 3 ![variableTerm 1, variableTerm 0] inRange := by
      apply fixed₁; intro i; match i with
      | ⟨0, _⟩ => simp [h1]
      | ⟨1, _⟩ => simp [Ne.symm hz]
    rw [ha, hb]

/-- Arithmetical induction on the internal index, with no predicate for truth. -/
theorem only_template (base : Semisentence ℒₒᵣ 2) (k : V) : ∀ n : V, Only 0 (template base n k) := by
  intro n
  induction n using paInd
  · unfold Only template; arith_def
  case z => exact only_first base k
  case step n ih =>
    rw [template_succ]; intro z r hz
    rw [sub_or, ih z r hz, only_critical base k _ ih z r hz]

noncomputable def atCode (base : Semisentence ℒₒᵣ 2) (n k w : V) : V :=
  replace 0 (num w) (template base n k)

theorem sent_atCode (base : Semisentence ℒₒᵣ 2) (n k w : V) : Sent (atCode base n k w) :=
  sentInstance (sent_all (only_template base k n)) w

/-- Takes `⟪n, ⟪k,w⟫⟫` to the closed numeral instance of the generated template. -/
def atProgram (base : Semisentence ℒₒᵣ 2) : Program :=
  .replace .zero (.num (.snd (.snd .arg))) (.call (templateProgram base) (.pair (.fst .arg) (.fst (.snd .arg))))

@[simp] theorem eval_atProgram (base : Semisentence ℒₒᵣ 2) (n k w : V) :
    (atProgram base).eval ⟪n,⟪k,w⟫⟫ = atCode base n k w := by
  simp [atProgram, atCode, template]

/-- `j+1` conjuncts, starting with `¬P₀` and associating to the left. -/
def negPrefixProgram (base : Semisentence ℒₒᵣ 2) : Program :=
  .recN (.neg (.call (atProgram base) (.pair .zero .arg)))
    (.conj Program.acc (.neg (.call (atProgram base) (.pair (.plus Program.k .one) Program.par))))

noncomputable def negPrefix (base : Semisentence ℒₒᵣ 2) (n k w : V) : V :=
  (negPrefixProgram base).eval ⟪n,⟪k,w⟫⟫

theorem negPrefix_zero (base : Semisentence ℒₒᵣ 2) (k w : V) :
    negPrefix base 0 k w = Code.neg (atCode base 0 k w) := by simp [negPrefix, negPrefixProgram]

theorem negPrefix_succ (base : Semisentence ℒₒᵣ 2) (n k w : V) :
    negPrefix base (n+1) k w = Code.and (negPrefix base n k w) (Code.neg (atCode base (n+1) k w)) := by
  unfold negPrefix negPrefixProgram; rw [Program.eval_rec_succ]; simp [Program.k, Program.acc, Program.par]

def lowProgram (base : Semisentence ℒₒᵣ 2) : Program := .imp (.neg (atProgram base)) (negPrefixProgram base)

theorem atProgram_primrec (base : Semisentence ℒₒᵣ 2) : Primrec (Native.run (atProgram base)) :=
  Native.run_primrec _

end PropSnd.NumeralRule.Internal
