import PropSnd.Witness.Assignment

/-!
# Round 7 (R7-a): five-symbol formula codes

Paper 3, §1: "Take `ℒ = {0, S, +, ×, =}`, with `¬, ∧, ∨, ∃, ∀` as logical symbols."
The codes of rounds 1–6 have `=, ¬, ∧, ∀` as the only formula constructors (decision D1);
this file adds a second coding of formulas in which all five logical symbols are primitive.

**What is kept.** Term codes (`0`, `4v+1`, `4t+2`, `4⟪t,u⟫+3`, `4⟪t,u⟫+4`), variable
indices, numerals `num a`, term substitution `replaceTerm`, term values `value`,
closedness `ClosedTerm`, and internal lists are exactly those of the project. Only the
formula constructors change: the tag is taken modulo `6`,
* `eqn5 t u = 6⟪t,u⟫`, `neg5 p = 6p+1`, `and5 p q = 6⟪p,q⟫+2`, `allQ5 v p = 6⟪v,p⟫+3`,
  `or5 p q = 6⟪p,q⟫+4`, `exQ5 v p = 6⟪v,p⟫+5`.
Every number is the code of exactly one five-symbol formula (`formulaCases5` and the
injectivity lemmas), as for the three-symbol codes; there are no ill-formed formula codes,
and the content of "legality" is sentencehood and, for assignments, the length condition.

**Syntax, in an arbitrary model `V` of PA, for every internal code.**
* `replace5 x r f`: substitution of the term `r` for the free occurrences of the variable
  `x`, one course-of-values recursion on codes (`Program.byCode`), hence a total function
  with a fixed parameter-free arithmetic graph. Clauses: `sub5_eqn`, `sub5_neg`, `sub5_and`,
  `sub5_or`, `sub5_allQ`, `sub5_exQ` (at a binder for `x` the substitution stops; bound
  variable names are left unchanged).
* `Sent5 f :≡ ∀ x r, replace5 x r f = f` and `FreeIn5 v f :≡ ∃ r, replace5 v r f ≠ f`, the
  same definitions as the project's `Sent` and `FreeIn`. `freeIn5_lt`: free variables are
  below the code.
* `simul5 xs ts f`: internal simultaneous substitution along internal lists of any internal
  length (iterated `replace5`, as round 4's `simul`).
* `fvl5 f`: the canonical free-variable list (the filter of `v < f` by `FreeIn5 v f`, as
  round 6's `fvl`), `close5 f α = simul5 (fvl5 f) (numList α) f`, `Legal5 f α :≡
  len α = len (fvl5 f)`.
All inductions are PA inductions on codes or positions, for arithmetic predicates.
-/

namespace PropSnd.Five
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Hilbert.Simul PropSnd.Witness
open Code

open private replaceTerm_small lt_variableTerm from PropSnd.Witness.Assignment

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-! ### Codes and their programs -/

/-- `t = u`. -/
noncomputable def eqn5 (t u : V) : V := ⟪t, u⟫ * 6
/-- `¬p`. -/
def neg5 (p : V) : V := p * 6 + 1
/-- `p ∧ q`. -/
noncomputable def and5 (p q : V) : V := ⟪p, q⟫ * 6 + 2
/-- `∀v p`. -/
noncomputable def allQ5 (v p : V) : V := ⟪v, p⟫ * 6 + 3
/-- `p ∨ q`. -/
noncomputable def or5 (p q : V) : V := ⟪p, q⟫ * 6 + 4
/-- `∃v p`. -/
noncomputable def exQ5 (v p : V) : V := ⟪v, p⟫ * 6 + 5

section programs
open Program

def tag6 (i : Nat) (p : Program) : Program := plus (times p (constant 6)) (constant i)
def eqn5P (t u : Program) : Program := tag6 0 (.pair t u)
def neg5P (p : Program) : Program := tag6 1 p
def and5P (p q : Program) : Program := tag6 2 (.pair p q)
def allQ5P (v p : Program) : Program := tag6 3 (.pair v p)
def or5P (p q : Program) : Program := tag6 4 (.pair p q)
def exQ5P (v p : Program) : Program := tag6 5 (.pair v p)

/-- One step of substitution, parameter `⟪x, r⟫`; earlier values in `acc`. -/
def replace5Step : Program :=
  let payload := quot k (constant 6)
  let kind := modulo k (constant 6)
  let l := fst payload
  let r := snd payload
  condEq kind zero (eqn5P (Program.replaceTerm (fst par) (snd par) l)
      (Program.replaceTerm (fst par) (snd par) r)) <|
    condEq kind one (neg5P (entry acc payload)) <|
    condEq kind (constant 2) (and5P (entry acc l) (entry acc r)) <|
    condEq kind (constant 3) (condEq l (fst par) k (allQ5P l (entry acc r))) <|
    condEq kind (constant 4) (or5P (entry acc l) (entry acc r)) <|
    condEq l (fst par) k (exQ5P l (entry acc r))

def replace5P (x r f : Program) : Program := byCode replace5Step f (.pair x r)

end programs

@[simp] theorem eval_eqn5P (p q : Program) (x : V) : (eqn5P p q).eval x = eqn5 (p.eval x) (q.eval x) := by
  simp [eqn5P, tag6, eqn5]
@[simp] theorem eval_neg5P (p : Program) (x : V) : (neg5P p).eval x = neg5 (p.eval x) := by
  simp [neg5P, tag6, neg5]
@[simp] theorem eval_and5P (p q : Program) (x : V) : (and5P p q).eval x = and5 (p.eval x) (q.eval x) := by
  simp [and5P, tag6, and5]
@[simp] theorem eval_allQ5P (p q : Program) (x : V) : (allQ5P p q).eval x = allQ5 (p.eval x) (q.eval x) := by
  simp [allQ5P, tag6, allQ5]
@[simp] theorem eval_or5P (p q : Program) (x : V) : (or5P p q).eval x = or5 (p.eval x) (q.eval x) := by
  simp [or5P, tag6, or5]
@[simp] theorem eval_exQ5P (p q : Program) (x : V) : (exQ5P p q).eval x = exQ5 (p.eval x) (q.eval x) := by
  simp [exQ5P, tag6, exQ5]

/-- Substitution of the term `r` for the free occurrences of `x` in the five-symbol formula `f`. -/
noncomputable def replace5 (x r f : V) : V :=
  (replace5P (.fst .arg) (.fst (.snd .arg)) (.snd (.snd .arg))).eval ⟪x, ⟪r, f⟫⟫

@[simp] theorem interp_replace5 (x r f : Program) (v : V) :
    (replace5P x r f).eval v = replace5 (x.eval v) (r.eval v) (f.eval v) := by
  simp [replace5, replace5P, Program.eval_below]

instance eqn5Def : Language.DefinableFunction₂ ℒₒᵣ (eqn5 (V := V)) := by unfold eqn5; arith_def
instance neg5Def : Language.DefinableFunction₁ ℒₒᵣ (neg5 (V := V)) := by unfold neg5; arith_def
instance and5Def : Language.DefinableFunction₂ ℒₒᵣ (and5 (V := V)) := by unfold and5; arith_def
instance allQ5Def : Language.DefinableFunction₂ ℒₒᵣ (allQ5 (V := V)) := by unfold allQ5; arith_def
instance or5Def : Language.DefinableFunction₂ ℒₒᵣ (or5 (V := V)) := by unfold or5; arith_def
instance exQ5Def : Language.DefinableFunction₂ ℒₒᵣ (exQ5 (V := V)) := by unfold exQ5; arith_def
instance replace5Def : Language.DefinableFunction₃ ℒₒᵣ (replace5 (V := V)) := by unfold replace5; arith_def

/-! ### Arithmetic of the tags -/

theorem tag6_div (x : V) (i : Nat) (h : i < 6) : (x * 6 + (i : V)) / 6 = x :=
  div_mul_add _ _ (by exact_mod_cast h)
theorem tag6_mod (x : V) (i : Nat) (h : i < 6) : (x * 6 + (i : V)) % 6 = i :=
  mod_mul_add_of_lt _ _ (by exact_mod_cast h)
theorem tag6_lt (x : V) (i : Nat) (h : 0 < i) : x < x * 6 + (i : V) :=
  lt_of_le_of_lt (le_mul_of_one_le_right (zero_le _) (by exact_mod_cast (by decide : 1 ≤ 6)))
    (lt_add_of_pos_right _ (by exact_mod_cast h))
theorem le_tag6 (x : V) (i : Nat) : x ≤ x * 6 + (i : V) :=
  (le_mul_of_one_le_right (zero_le _) (by exact_mod_cast (by decide : 1 ≤ 6))).trans le_self_add

private theorem mul6 {a b : V} (h : a * 6 = b * 6) : a = b :=
  (mul_left_inj' (by exact_mod_cast (by decide : (6:Nat) ≠ 0))).mp h

private theorem ep0 (x : V) : x * 6 = x * 6 + ((0 : Nat) : V) := by simp
private theorem c1 : (1 : V) = ((1 : Nat) : V) := by simp
private theorem c2 : (2 : V) = ((2 : Nat) : V) := by simp
private theorem c3 : (3 : V) = ((3 : Nat) : V) := by simp
private theorem c4 : (4 : V) = ((4 : Nat) : V) := by simp
private theorem c5 : (5 : V) = ((5 : Nat) : V) := by simp

theorem eqn5_div (t u : V) : eqn5 t u / 6 = ⟪t, u⟫ := by rw [eqn5, ep0, tag6_div _ _ (by decide)]
theorem eqn5_mod (t u : V) : eqn5 t u % 6 = 0 := by rw [eqn5, ep0, tag6_mod _ _ (by decide)]; simp
theorem neg5_div (p : V) : neg5 p / 6 = p := by rw [neg5, c1, tag6_div _ _ (by decide)]
theorem neg5_mod (p : V) : neg5 p % 6 = 1 := by rw [neg5, c1, tag6_mod _ _ (by decide)]
theorem and5_div (p q : V) : and5 p q / 6 = ⟪p, q⟫ := by rw [and5, c2, tag6_div _ _ (by decide)]
theorem and5_mod (p q : V) : and5 p q % 6 = 2 := by rw [and5, c2, tag6_mod _ _ (by decide)]
theorem allQ5_div (v p : V) : allQ5 v p / 6 = ⟪v, p⟫ := by rw [allQ5, c3, tag6_div _ _ (by decide)]
theorem allQ5_mod (v p : V) : allQ5 v p % 6 = 3 := by rw [allQ5, c3, tag6_mod _ _ (by decide)]
theorem or5_div (p q : V) : or5 p q / 6 = ⟪p, q⟫ := by rw [or5, c4, tag6_div _ _ (by decide)]
theorem or5_mod (p q : V) : or5 p q % 6 = 4 := by rw [or5, c4, tag6_mod _ _ (by decide)]
theorem exQ5_div (v p : V) : exQ5 v p / 6 = ⟪v, p⟫ := by rw [exQ5, c5, tag6_div _ _ (by decide)]
theorem exQ5_mod (v p : V) : exQ5 v p % 6 = 5 := by rw [exQ5, c5, tag6_mod _ _ (by decide)]

/-! ### Every number is a five-symbol formula code -/

private theorem split6 (a : V) : a % 6 = 0 ∨ a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 3 ∨ a % 6 = 4 ∨ a % 6 = 5 := by
  have h6 : a % 6 < 5 + 1 := by
    rw [show (5 : V) + 1 = 6 by exact_mod_cast (by decide : 5 + 1 = 6)]
    exact mod_lt a (b := 6) (by exact_mod_cast (by decide : 0 < 6))
  rcases lt_or_eq_of_le (lt_succ_iff_le.mp h6) with h5 | h5
  · have h5' : a % 6 < 4 + 1 := by
      rwa [show (4 : V) + 1 = 5 by exact_mod_cast (by decide : 4 + 1 = 5)]
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp h5') with h4 | h4
    · have h4' : a % 6 < 3 + 1 := by
        rwa [show (3 : V) + 1 = 4 by exact_mod_cast (by decide : 3 + 1 = 4)]
      rcases le_three_iff_eq_zero_or_one_or_two_or_three.mp (lt_succ_iff_le.mp h4') with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))

private theorem blocks6 (a : V) : a = (a / 6) * 6 + a % 6 := by
  simpa [mul_comm] using (div_add_mod a 6).symm

/-- Every number decodes as exactly one of the six formula constructors. -/
theorem formulaCases5 (c : V) : (∃ t u, c = eqn5 t u) ∨ (∃ p, c = neg5 p) ∨ (∃ p q, c = and5 p q) ∨
    (∃ v p, c = allQ5 v p) ∨ (∃ p q, c = or5 p q) ∨ (∃ v p, c = exQ5 v p) := by
  have eq := blocks6 c
  rcases split6 c with h | h | h | h | h | h <;> rw [h] at eq
  · exact Or.inl ⟨π₁ (c / 6), π₂ (c / 6), by simpa [eqn5] using eq⟩
  · exact Or.inr (Or.inl ⟨_, by simpa [neg5] using eq⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨π₁ (c / 6), π₂ (c / 6), by simpa [and5] using eq⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨π₁ (c / 6), π₂ (c / 6), by simpa [allQ5] using eq⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨π₁ (c / 6), π₂ (c / 6), by simpa [or5] using eq⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨π₁ (c / 6), π₂ (c / 6), by simpa [exQ5] using eq⟩))))

theorem eqn5_inj {a b c d : V} (h : eqn5 a b = eqn5 c d) : a = c ∧ b = d := pair_ext_iff.mp (mul6 h)
theorem neg5_inj {a b : V} (h : neg5 a = neg5 b) : a = b := mul6 (add_right_cancel h)
theorem and5_inj {a b c d : V} (h : and5 a b = and5 c d) : a = c ∧ b = d :=
  pair_ext_iff.mp (mul6 (add_right_cancel h))
theorem allQ5_inj {a b c d : V} (h : allQ5 a b = allQ5 c d) : a = c ∧ b = d :=
  pair_ext_iff.mp (mul6 (add_right_cancel h))
theorem or5_inj {a b c d : V} (h : or5 a b = or5 c d) : a = c ∧ b = d :=
  pair_ext_iff.mp (mul6 (add_right_cancel h))
theorem exQ5_inj {a b c d : V} (h : exQ5 a b = exQ5 c d) : a = c ∧ b = d :=
  pair_ext_iff.mp (mul6 (add_right_cancel h))

/-! ### Size of components -/

theorem lt_neg5 (p : V) : p < neg5 p := by
  simpa [neg5] using tag6_lt p 1 (by decide)
theorem lt_and5L (p q : V) : p < and5 p q :=
  (le_pair_left _ _).trans_lt (by simpa [and5] using tag6_lt ⟪p, q⟫ 2 (by decide))
theorem lt_and5R (p q : V) : q < and5 p q :=
  (le_pair_right _ _).trans_lt (by simpa [and5] using tag6_lt ⟪p, q⟫ 2 (by decide))
theorem lt_or5L (p q : V) : p < or5 p q :=
  (le_pair_left _ _).trans_lt (by simpa [or5] using tag6_lt ⟪p, q⟫ 4 (by decide))
theorem lt_or5R (p q : V) : q < or5 p q :=
  (le_pair_right _ _).trans_lt (by simpa [or5] using tag6_lt ⟪p, q⟫ 4 (by decide))
theorem lt_allQ5 (v p : V) : p < allQ5 v p :=
  (le_pair_right _ _).trans_lt (by simpa [allQ5] using tag6_lt ⟪v, p⟫ 3 (by decide))
theorem lt_exQ5 (v p : V) : p < exQ5 v p :=
  (le_pair_right _ _).trans_lt (by simpa [exQ5] using tag6_lt ⟪v, p⟫ 5 (by decide))
theorem le_eqn5L (t u : V) : t ≤ eqn5 t u :=
  (le_pair_left _ _).trans (le_mul_of_one_le_right (zero_le _) (by exact_mod_cast (by decide : 1 ≤ 6)))
theorem le_eqn5R (t u : V) : u ≤ eqn5 t u :=
  (le_pair_right _ _).trans (le_mul_of_one_le_right (zero_le _) (by exact_mod_cast (by decide : 1 ≤ 6)))

/-! ### The clauses of substitution -/

private theorem n10 : (1 : V) ≠ 0 := by exact_mod_cast (by decide : (1:ℕ) ≠ 0)
private theorem n20 : (2 : V) ≠ 0 := by exact_mod_cast (by decide : (2:ℕ) ≠ 0)
private theorem n21 : (2 : V) ≠ 1 := by exact_mod_cast (by decide : (2:ℕ) ≠ 1)
private theorem n30 : (3 : V) ≠ 0 := by exact_mod_cast (by decide : (3:ℕ) ≠ 0)
private theorem n31 : (3 : V) ≠ 1 := by exact_mod_cast (by decide : (3:ℕ) ≠ 1)
private theorem n32 : (3 : V) ≠ 2 := by exact_mod_cast (by decide : (3:ℕ) ≠ 2)
private theorem n40 : (4 : V) ≠ 0 := by exact_mod_cast (by decide : (4:ℕ) ≠ 0)
private theorem n41 : (4 : V) ≠ 1 := by exact_mod_cast (by decide : (4:ℕ) ≠ 1)
private theorem n42 : (4 : V) ≠ 2 := by exact_mod_cast (by decide : (4:ℕ) ≠ 2)
private theorem n43 : (4 : V) ≠ 3 := by exact_mod_cast (by decide : (4:ℕ) ≠ 3)
private theorem n50 : (5 : V) ≠ 0 := by exact_mod_cast (by decide : (5:ℕ) ≠ 0)
private theorem n51 : (5 : V) ≠ 1 := by exact_mod_cast (by decide : (5:ℕ) ≠ 1)
private theorem n52 : (5 : V) ≠ 2 := by exact_mod_cast (by decide : (5:ℕ) ≠ 2)
private theorem n53 : (5 : V) ≠ 3 := by exact_mod_cast (by decide : (5:ℕ) ≠ 3)
private theorem n54 : (5 : V) ≠ 4 := by exact_mod_cast (by decide : (5:ℕ) ≠ 4)

private theorem replace5_unfold (x r n : V) :
    replace5 x r n = replace5Step.eval ⟪n, ⟪Program.tab replace5Step n ⟪x, r⟫, ⟪x, r⟫⟫⟫ := by
  simp [replace5, replace5P, Program.eval_below]

private theorem prev5 (x r n i : V) (h : i < n) :
    nth (Program.tab replace5Step n ⟪x, r⟫) i = replace5 x r i := by
  rw [Program.tab_entry _ _ _ _ h, replace5_unfold]

private theorem step5_eval (n h x r : V) :
    replace5Step.eval ⟪n, ⟪h, ⟪x, r⟫⟫⟫ =
      if n % 6 = 0 then eqn5 (replaceTerm x r (π₁ (n / 6))) (replaceTerm x r (π₂ (n / 6)))
      else if n % 6 = 1 then neg5 (nth h (n / 6))
      else if n % 6 = 2 then and5 (nth h (π₁ (n / 6))) (nth h (π₂ (n / 6)))
      else if n % 6 = 3 then (if π₁ (n / 6) = x then n else allQ5 (π₁ (n / 6)) (nth h (π₂ (n / 6))))
      else if n % 6 = 4 then or5 (nth h (π₁ (n / 6))) (nth h (π₂ (n / 6)))
      else (if π₁ (n / 6) = x then n else exQ5 (π₁ (n / 6)) (nth h (π₂ (n / 6)))) := by
  simp [replace5Step, Program.k, Program.par, Program.acc]

@[simp] theorem sub5_eqn (x r t u : V) :
    replace5 x r (eqn5 t u) = eqn5 (replaceTerm x r t) (replaceTerm x r u) := by
  rw [replace5_unfold, step5_eval, eqn5_mod, if_pos rfl, eqn5_div, pi₁_pair, pi₂_pair]

@[simp] theorem sub5_neg (x r p : V) : replace5 x r (neg5 p) = neg5 (replace5 x r p) := by
  rw [replace5_unfold, step5_eval, neg5_mod, if_neg n10, if_pos rfl, neg5_div, prev5 _ _ _ _ (lt_neg5 p)]

@[simp] theorem sub5_and (x r p q : V) :
    replace5 x r (and5 p q) = and5 (replace5 x r p) (replace5 x r q) := by
  rw [replace5_unfold, step5_eval, and5_mod, if_neg n20, if_neg n21, if_pos rfl, and5_div, pi₁_pair,
    pi₂_pair, prev5 _ _ _ _ (lt_and5L p q), prev5 _ _ _ _ (lt_and5R p q)]

@[simp] theorem sub5_allQ (x r v p : V) :
    replace5 x r (allQ5 v p) = if v = x then allQ5 v p else allQ5 v (replace5 x r p) := by
  rw [replace5_unfold, step5_eval, allQ5_mod, if_neg n30, if_neg n31, if_neg n32, if_pos rfl, allQ5_div,
    pi₁_pair, pi₂_pair, prev5 _ _ _ _ (lt_allQ5 v p)]

@[simp] theorem sub5_or (x r p q : V) :
    replace5 x r (or5 p q) = or5 (replace5 x r p) (replace5 x r q) := by
  rw [replace5_unfold, step5_eval, or5_mod, if_neg n40, if_neg n41, if_neg n42, if_neg n43, if_pos rfl,
    or5_div, pi₁_pair, pi₂_pair, prev5 _ _ _ _ (lt_or5L p q), prev5 _ _ _ _ (lt_or5R p q)]

@[simp] theorem sub5_exQ (x r v p : V) :
    replace5 x r (exQ5 v p) = if v = x then exQ5 v p else exQ5 v (replace5 x r p) := by
  rw [replace5_unfold, step5_eval, exQ5_mod, if_neg n50, if_neg n51, if_neg n52, if_neg n53, if_neg n54,
    exQ5_div, pi₁_pair, pi₂_pair, prev5 _ _ _ _ (lt_exQ5 v p)]

/-! ### Sentences and free variables -/

/-- A five-symbol sentence: no substitution changes it (the project's definition of `Sent`). -/
def Sent5 (f : V) : Prop := ∀ x r : V, replace5 x r f = f
/-- `v` is free in the five-symbol formula `f` (the project's definition of `FreeIn`). -/
def FreeIn5 (v f : V) : Prop := ∃ r, replace5 v r f ≠ f

instance sent5Def : Language.DefinablePred ℒₒᵣ (Sent5 (V := V)) := by unfold Sent5; arith_def
instance freeIn5Def : Language.DefinableRel ℒₒᵣ (FreeIn5 (V := V)) := by unfold FreeIn5; arith_def

theorem sent5_iff_not_freeIn5 (f : V) : Sent5 f ↔ ∀ v, ¬ FreeIn5 v f := by
  constructor
  · rintro h v ⟨r, hr⟩; exact hr (h v r)
  · intro h v r
    by_contra hr; exact h v ⟨r, hr⟩

/-- Substitution for a variable whose term code exceeds the formula code changes nothing. -/
theorem replace5_small (v r : V) : ∀ f : V, f < variableTerm v → replace5 v r f = f := by
  apply paStrong (P := fun f : V => f < variableTerm v → replace5 v r f = f)
  · arith_def
  intro f ih h
  rcases formulaCases5 f with ⟨t, u, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨w, p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨w, p, rfl⟩
  · rw [sub5_eqn, replaceTerm_small v r t ((le_eqn5L t u).trans_lt h),
      replaceTerm_small v r u ((le_eqn5R t u).trans_lt h)]
  · rw [sub5_neg, ih p (lt_neg5 p) ((lt_neg5 p).trans h)]
  · rw [sub5_and, ih p (lt_and5L p q) ((lt_and5L p q).trans h), ih q (lt_and5R p q) ((lt_and5R p q).trans h)]
  · rw [sub5_allQ]
    split_ifs
    · rfl
    · rw [ih p (lt_allQ5 w p) ((lt_allQ5 w p).trans h)]
  · rw [sub5_or, ih p (lt_or5L p q) ((lt_or5L p q).trans h), ih q (lt_or5R p q) ((lt_or5R p q).trans h)]
  · rw [sub5_exQ]
    split_ifs
    · rfl
    · rw [ih p (lt_exQ5 w p) ((lt_exQ5 w p).trans h)]

theorem freeIn5_lt {v f : V} (h : FreeIn5 v f) : v < f := by
  by_contra hn
  obtain ⟨r, hr⟩ := h
  exact hr (replace5_small v r f ((not_lt.mp hn).trans_lt (lt_variableTerm v)))

/-! ### Simultaneous substitution -/

section programs
open Program

/-- Step: with parameter `⟪xs, ⟪ts, f⟫⟫`, replace `xs_k` by `ts_k` in the accumulator. -/
def simul5Step : Program := replace5P (entry (fst par) k) (entry (fst (snd par)) k) acc
/-- Input `⟪n, ⟪xs, ⟪ts, f⟫⟫⟫`. -/
def simul5Prog : Program := recN (snd (snd arg)) simul5Step

/-- Free-variable filter: append `k` when `k` is free in the parameter. -/
def fvl5Step : Program := condEq (replace5P k zero par) par acc (snoc acc k)
/-- Input `⟪n, φ⟫`. -/
def fvl5Prog : Program := recN zero fvl5Step

end programs

/-- The first `n` steps of the simultaneous substitution of `ts` for `xs`. -/
noncomputable def simulUpTo5 (n xs ts f : V) : V := simul5Prog.eval ⟪n, ⟪xs, ⟪ts, f⟫⟫⟫
/-- Simultaneous substitution of the internal list `ts` for the internal list `xs`. -/
noncomputable def simul5 (xs ts f : V) : V := simulUpTo5 (len xs) xs ts f

@[simp] theorem simulUpTo5_zero (xs ts f : V) : simulUpTo5 0 xs ts f = f := by
  simp [simulUpTo5, simul5Prog]
theorem simulUpTo5_succ (n xs ts f : V) :
    simulUpTo5 (n + 1) xs ts f = replace5 (nth xs n) (nth ts n) (simulUpTo5 n xs ts f) := by
  unfold simulUpTo5 simul5Prog; rw [Program.eval_rec_succ]
  simp [simul5Step, Program.k, Program.acc, Program.par]

instance simulUpTo5Def : Language.DefinableFunction₄ ℒₒᵣ (simulUpTo5 (V := V)) := by
  unfold simulUpTo5; arith_def
instance simul5Def : Language.DefinableFunction₃ ℒₒᵣ (simul5 (V := V)) := by
  unfold simul5 simulUpTo5; arith_def

/-! ### The canonical free-variable list, closing, legality -/

/-- The free variables of `φ` below `n`, in increasing order. -/
noncomputable def fvlUpTo5 (n f : V) : V := fvl5Prog.eval ⟪n, f⟫
/-- **The free-variable list** of the five-symbol formula `φ`, in increasing order. -/
noncomputable def fvl5 (f : V) : V := fvlUpTo5 f f

instance fvlUpTo5Def : Language.DefinableFunction₂ ℒₒᵣ (fvlUpTo5 (V := V)) := by
  unfold fvlUpTo5; arith_def
instance fvl5Def : Language.DefinableFunction₁ ℒₒᵣ (fvl5 (V := V)) := by unfold fvl5 fvlUpTo5; arith_def

@[simp] theorem fvlUpTo5_zero (f : V) : fvlUpTo5 0 f = 0 := by simp [fvlUpTo5, fvl5Prog]

theorem fvlUpTo5_succ (n f : V) :
    fvlUpTo5 (n + 1) f = if replace5 n 0 f = f then fvlUpTo5 n f else concat (fvlUpTo5 n f) n := by
  unfold fvlUpTo5 fvl5Prog; rw [Program.eval_rec_succ]
  simp [fvl5Step, Program.k, Program.acc, Program.par]

/-- **Closing** a five-symbol formula: `c(φ, α) = φ[ᾱ / fvl₅ φ]`. -/
noncomputable def close5 (f α : V) : V := simul5 (fvl5 f) (numList α) f

instance close5Def : Language.DefinableFunction₂ ℒₒᵣ (close5 (V := V)) := by
  unfold close5 simul5 simulUpTo5; arith_def

/-- `α` is a canonical assignment to `φ`: its length is that of the free-variable list. -/
def Legal5 (f α : V) : Prop := len α = len (fvl5 f)

instance legal5Def : Language.DefinableRel ℒₒᵣ (Legal5 (V := V)) := by unfold Legal5; arith_def

end PropSnd.Five
