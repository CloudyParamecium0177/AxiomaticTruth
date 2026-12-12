import PropSnd.Witness.SimulBinder
import PropSnd.Witness.Functional

/-!
# Round 6 (N7, part 1): normalization of maximal variable-free terms

Paper 3, paragraph "A regular target": "Let `N` replace every maximal variable-free term in
a formula by the successor numeral for its value." Everything is stated in an arbitrary
model of PA, for all internal codes (standard or not), and for internal lists of any
internal length.

**Definitions** (each one course-of-values recursion on codes, `Program.byCode`, hence a
total function with a fixed parameter-free arithmetic graph; `provablyFunctional_program`
of R5-g gives PA-provable totality of each graph).
* `cbit t ∈ {0,1}`: the closedness bit of a term code; `closed_iff_cbit`:
  `ClosedTerm t ↔ cbit t = 1` (`ClosedTerm` is the project's definition
  `∀ x r, t[r/x] = t`).
* `nt t`: term normalization. A closed term goes to `num (value t)`; a variable stays; an
  open compound term keeps its outer symbol and normalizes its immediate subterms. So the
  maximal closed subterms are exactly the ones replaced.
* `nf f`: formula normalization: `nt` at both sides of each equation; `¬`, `∧`, `∀v`
  (variable name kept) are copied.

In the coding of this project every number is the code of exactly one term and of exactly
one formula (`termCases`, `formulaCases`, injectivity of the constructors), so syntactic
legality of the outputs is automatic; the content of "legality" is that `nt`, `nf` follow
the displayed clauses on every code.

**Results.**
* Clauses: `nt_closed`, `nt_var`, `nt_succ_open`, `nt_add_open`, `nt_mul_open`, `nt_zero`;
  `nf_eqn`, `nf_neg`, `nf_and`, `nf_allQ`; derived connectives `nf_or`, `nf_imp`,
  `nf_iff`, `nf_exQ` (commutation with all logical constructors).
* Preservation: `value_nt` (`value (nt t) = value t`, closed or not), `closed_nt_iff`,
  `occurs_nt_iff`, `freeIn_nf_iff` (free variables), `sent_nf_iff` (sentencehood),
  `sk_nf` (logical tree).
* Idempotence: `nt_nt`, `nf_nf`.
* `nf_replace_nf`: `N(N(θ)[t/v]) = N(θ[t/v])` for closed `t` (the display of the paper).
* `nf_replace_congr`: `N(θ[s/v]) = N(θ[t/v])` for closed `s, t` with `s° = t°`.
* Simultaneous substitution of internal tuples of any internal length:
  `nf_simul_congr` (`N(θ[s⃗/x⃗]) = N(θ[t⃗/x⃗])` for pairwise equal-valued closed tuples),
  proved as in the paper: by induction on the formula, with the term identity
  `nt_simulTerm_congr` (term induction: at a replaced variable both sides are the numeral
  of the common value; at an open compound term the normalized subterms agree; at a term
  made closed the values agree), and at a binder `∀y` the bound variable removed from both
  lists (`nf_simul_allQ`, round-5 `simul_allQ_del`; `delX_indep`, `delT_pair_spec` say that
  the two deleted lists stay aligned). `nf_simulUpTo_congr` is a second proof, by
  induction on the internal length, from the single-substitution identities.
  Distinctness of the variables is not needed for these identities.
All inductions are PA inductions on codes or on list positions for arithmetic predicates;
no truth predicate occurs in this file.
-/

namespace PropSnd.Witness
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Hilbert.Simul PropSnd.Hilbert.Tree
open Code

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-! ### Programs -/

section programs
open Program

@[simp] theorem eval_succTermP (p : Program) (x : V) : (Program.succTerm p).eval x = Code.succ (p.eval x) := by
  simp [Program.succTerm, Program.tag, Code.succ]
@[simp] theorem eval_addTermP (p q : Program) (x : V) :
    (Program.addTerm p q).eval x = Code.add (p.eval x) (q.eval x) := by
  simp [Program.addTerm, Program.tag, Code.add]
@[simp] theorem eval_mulTermP (p q : Program) (x : V) :
    (Program.mulTerm p q).eval x = Code.mul (p.eval x) (q.eval x) := by
  simp [Program.mulTerm, Program.tag, Code.mul]
@[simp] theorem eval_allQP (p q : Program) (x : V) :
    (Program.allQ p q).eval x = Code.allQ (p.eval x) (q.eval x) := by
  simp [Program.allQ, Program.tag, Code.allQ]

/-- Closedness bit: `0 ↦ 1`, variables `↦ 0`, `S t ↦ cbit t`, `t+u, t·u ↦ cbit t · cbit u`. -/
def cbitStep : Program :=
  let u := minus k one
  let d := quot u (constant 4)
  let m := modulo u (constant 4)
  condEq k zero one <| condEq m zero zero <| condEq m one (entry acc d) <|
    times (entry acc (fst d)) (entry acc (snd d))

def cbitProg : Program := byCode cbitStep arg zero

/-- The value program of `Arithmetic/Value.lean`. -/
def valueProg : Program := byCode Code.valueStep arg zero

/-- Term normalization step. -/
def ntStep : Program :=
  let u := minus k one
  let d := quot u (constant 4)
  let m := modulo u (constant 4)
  condEq (call cbitProg k) one (num (call valueProg k)) <|
    condEq m zero k <|
    condEq m one (succTerm (entry acc d)) <|
    condEq m (constant 2) (addTerm (entry acc (fst d)) (entry acc (snd d)))
      (mulTerm (entry acc (fst d)) (entry acc (snd d)))

def ntProg : Program := byCode ntStep arg zero

/-- Formula normalization step. -/
def nfStep : Program :=
  let d := quot k (constant 4)
  let m := modulo k (constant 4)
  condEq m zero (eqn (call ntProg (fst d)) (call ntProg (snd d))) <|
    condEq m one (neg (entry acc d)) <|
    condEq m (constant 2) (conj (entry acc (fst d)) (entry acc (snd d))) <|
    allQ (fst d) (entry acc (snd d))

def nfProg : Program := byCode nfStep arg zero

end programs

/-- The closedness bit of a term code. -/
noncomputable def cbit (t : V) : V := cbitProg.eval t
/-- Term normalization `N` on term codes. -/
noncomputable def nt (t : V) : V := ntProg.eval t
/-- Formula normalization `N` on formula codes. -/
noncomputable def nf (f : V) : V := nfProg.eval f

instance cbitDef : Language.DefinableFunction₁ ℒₒᵣ (cbit (V := V)) := by unfold cbit; exact progDef _
instance ntDef : Language.DefinableFunction₁ ℒₒᵣ (nt (V := V)) := by unfold nt; exact progDef _
instance nfDef : Language.DefinableFunction₁ ℒₒᵣ (nf (V := V)) := by unfold nf; exact progDef _

theorem value_eq_valueProg (t : V) : valueProg.eval t = value t := rfl

/-! ### Small facts about codes -/

private theorem lt_succT (u : V) : u < succ u := by simpa [succ] using tag_lt u 2 (by decide)
private theorem lt_addL (u w : V) : u < Code.add u w :=
  (le_pair_left _ _).trans_lt (by simpa [Code.add] using tag_lt ⟪u, w⟫ 3 (by decide))
private theorem lt_addR (u w : V) : w < Code.add u w :=
  (le_pair_right _ _).trans_lt (by simpa [Code.add] using tag_lt ⟪u, w⟫ 3 (by decide))
private theorem lt_mulL (u w : V) : u < Code.mul u w :=
  (le_pair_left _ _).trans_lt (by simpa [Code.mul] using tag_lt ⟪u, w⟫ 4 (by decide))
private theorem lt_mulR (u w : V) : w < Code.mul u w :=
  (le_pair_right _ _).trans_lt (by simpa [Code.mul] using tag_lt ⟪u, w⟫ 4 (by decide))
private theorem lt_negF (p : V) : p < Code.neg p := by simpa [Code.neg] using tag_lt p 1 (by decide)
private theorem lt_andL (p q : V) : p < Code.and p q :=
  (le_pair_left _ _).trans_lt (by simpa [Code.and] using tag_lt ⟪p, q⟫ 2 (by decide))
private theorem lt_andR (p q : V) : q < Code.and p q :=
  (le_pair_right _ _).trans_lt (by simpa [Code.and] using tag_lt ⟪p, q⟫ 2 (by decide))
private theorem lt_allQF (y p : V) : p < Code.allQ y p :=
  (le_pair_right _ _).trans_lt (by simpa [Code.allQ] using tag_lt ⟪y, p⟫ 3 (by decide))

private theorem n0 : (0 : V) ≠ 1 := by exact_mod_cast (by decide : (0:ℕ) ≠ 1)
private theorem n10 : (1 : V) ≠ 0 := by exact_mod_cast (by decide : (1:ℕ) ≠ 0)
private theorem n20 : (2 : V) ≠ 0 := by exact_mod_cast (by decide : (2:ℕ) ≠ 0)
private theorem n21 : (2 : V) ≠ 1 := by exact_mod_cast (by decide : (2:ℕ) ≠ 1)
private theorem n30 : (3 : V) ≠ 0 := by exact_mod_cast (by decide : (3:ℕ) ≠ 0)
private theorem n31 : (3 : V) ≠ 1 := by exact_mod_cast (by decide : (3:ℕ) ≠ 1)
private theorem n32 : (3 : V) ≠ 2 := by exact_mod_cast (by decide : (3:ℕ) ≠ 2)

/-- Decomposition of nonzero term codes. -/
private theorem var_pred (v : V) : variableTerm v - 1 = v * 4 + (0 : V) := by simp [variableTerm]
private theorem succ_pred (t : V) : succ t - 1 = t * 4 + (1 : V) := by simpa using pred_tag t 1
private theorem add_pred (t u : V) : Code.add t u - 1 = ⟪t, u⟫ * 4 + (2 : V) := by simpa using pred_tag ⟪t, u⟫ 2
private theorem mul_pred (t u : V) : Code.mul t u - 1 = ⟪t, u⟫ * 4 + (3 : V) := by simpa using pred_tag ⟪t, u⟫ 3

private theorem var_pos (v : V) : variableTerm v ≠ 0 := variableTerm_ne_zero v
private theorem succ_pos (t : V) : succ t ≠ 0 :=
  ne_of_gt (lt_of_le_of_lt (zero_le t) (lt_succT t))
private theorem add_pos (t u : V) : Code.add t u ≠ 0 :=
  ne_of_gt (lt_of_le_of_lt (zero_le t) (lt_addL t u))
private theorem mul_pos (t u : V) : Code.mul t u ≠ 0 :=
  ne_of_gt (lt_of_le_of_lt (zero_le t) (lt_mulL t u))

/-! ### The closedness bit -/

private theorem unfoldCbit (t : V) : cbit t = cbitStep.eval ⟪t, ⟪Program.tab cbitStep t 0, 0⟫⟫ := by
  simp [cbit, cbitProg, Program.eval_below]

private theorem prevCbit (t a : V) (h : a < t) : nth (Program.tab cbitStep t 0) a = cbit a := by
  rw [Program.tab_entry _ _ _ _ h, unfoldCbit]

private theorem cbitStep_eval (t hist : V) :
    cbitStep.eval ⟪t, ⟪hist, 0⟫⟫ =
      if t = 0 then 1 else if (t - 1) % 4 = 0 then 0
      else if (t - 1) % 4 = 1 then nth hist ((t - 1) / 4)
      else nth hist (π₁ ((t - 1) / 4)) * nth hist (π₂ ((t - 1) / 4)) := by
  simp [cbitStep, Program.k, Program.acc]

@[simp] theorem cbit_zero : cbit (0 : V) = 1 := by rw [unfoldCbit, cbitStep_eval]; simp

@[simp] theorem cbit_var (v : V) : cbit (variableTerm v) = 0 := by
  rw [unfoldCbit, cbitStep_eval, if_neg (var_pos v), var_pred]; simp

@[simp] theorem cbit_succ (t : V) : cbit (succ t) = cbit t := by
  have d : (succ t - 1) / 4 = t := by rw [succ_pred]; simpa using tag_div t 1 (by decide)
  have m : (succ t - 1) % 4 = 1 := by rw [succ_pred]; simp
  rw [unfoldCbit, cbitStep_eval, if_neg (succ_pos t), m, if_neg n10, if_pos rfl, d, prevCbit _ _ (lt_succT t)]

@[simp] theorem cbit_add (t u : V) : cbit (Code.add t u) = cbit t * cbit u := by
  have d : (Code.add t u - 1) / 4 = ⟪t, u⟫ := by rw [add_pred]; simpa using tag_div ⟪t, u⟫ 2 (by decide)
  have m : (Code.add t u - 1) % 4 = 2 := by rw [add_pred]; simpa using tag_mod ⟪t, u⟫ 2 (by decide)
  rw [unfoldCbit, cbitStep_eval, if_neg (add_pos t u), m, if_neg n20, if_neg n21, d, pi₁_pair, pi₂_pair,
    prevCbit _ _ (lt_addL t u), prevCbit _ _ (lt_addR t u)]

@[simp] theorem cbit_mul (t u : V) : cbit (Code.mul t u) = cbit t * cbit u := by
  have d : (Code.mul t u - 1) / 4 = ⟪t, u⟫ := by rw [mul_pred]; simpa using tag_div ⟪t, u⟫ 3 (by decide)
  have m : (Code.mul t u - 1) % 4 = 3 := by rw [mul_pred]; simpa using tag_mod ⟪t, u⟫ 3 (by decide)
  rw [unfoldCbit, cbitStep_eval, if_neg (mul_pos t u), m, if_neg n30, if_neg n31, d, pi₁_pair, pi₂_pair,
    prevCbit _ _ (lt_mulL t u), prevCbit _ _ (lt_mulR t u)]

/-! ### Closedness: structure -/

theorem closed_zero' : ClosedTerm (0 : V) := fun x r => sub_zero x r

theorem not_closed_var (v : V) : ¬ ClosedTerm (variableTerm v) := by
  intro h
  have e := h v 0
  rw [sub_variableTerm, if_pos rfl] at e
  exact var_pos v e.symm

theorem closed_succ_iff (t : V) : ClosedTerm (succ t) ↔ ClosedTerm t := by
  constructor
  · intro h x r; exact succ_inj (by rw [← sub_succ]; exact h x r)
  · intro h x r; rw [sub_succ, h x r]

theorem closed_add_iff (t u : V) : ClosedTerm (Code.add t u) ↔ ClosedTerm t ∧ ClosedTerm u := by
  constructor
  · intro h
    exact ⟨fun x r => (add_inj (by rw [← Code.sub_add]; exact h x r)).1,
      fun x r => (add_inj (by rw [← Code.sub_add]; exact h x r)).2⟩
  · rintro ⟨h1, h2⟩ x r; rw [Code.sub_add, h1 x r, h2 x r]

theorem closed_mul_iff (t u : V) : ClosedTerm (Code.mul t u) ↔ ClosedTerm t ∧ ClosedTerm u := by
  constructor
  · intro h
    exact ⟨fun x r => (mul_inj (by rw [← Code.sub_mul]; exact h x r)).1,
      fun x r => (mul_inj (by rw [← Code.sub_mul]; exact h x r)).2⟩
  · rintro ⟨h1, h2⟩ x r; rw [Code.sub_mul, h1 x r, h2 x r]

private theorem mul_eq_one_iff {a b : V} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    a * b = 1 ↔ a = 1 ∧ b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

/-- The bit is `0` or `1`, and it is `1` exactly on closed terms. -/
theorem cbit_spec : ∀ t : V, (cbit t = 0 ∨ cbit t = 1) ∧ (ClosedTerm t ↔ cbit t = 1) := by
  apply paStrong
  · unfold Code.ClosedTerm; arith_def
  intro t ih
  rcases termCases t with rfl | ⟨y, rfl⟩ | ⟨u, rfl⟩ | ⟨u, w, rfl⟩ | ⟨u, w, rfl⟩
  · simp [closed_zero']
  · simp [not_closed_var]
  · rw [cbit_succ, closed_succ_iff]; exact ih u (lt_succT u)
  · obtain ⟨b1, c1⟩ := ih u (lt_addL u w)
    obtain ⟨b2, c2⟩ := ih w (lt_addR u w)
    rw [cbit_add, closed_add_iff, c1, c2, mul_eq_one_iff b1 b2]
    refine ⟨?_, Iff.rfl⟩
    rcases b1 with h | h <;> rcases b2 with h' | h' <;> simp [h, h']
  · obtain ⟨b1, c1⟩ := ih u (lt_mulL u w)
    obtain ⟨b2, c2⟩ := ih w (lt_mulR u w)
    rw [cbit_mul, closed_mul_iff, c1, c2, mul_eq_one_iff b1 b2]
    refine ⟨?_, Iff.rfl⟩
    rcases b1 with h | h <;> rcases b2 with h' | h' <;> simp [h, h']

theorem closed_iff_cbit (t : V) : ClosedTerm t ↔ cbit t = 1 := (cbit_spec t).2

/-! ### Term normalization: clauses -/

private theorem unfoldNt (t : V) : nt t = ntStep.eval ⟪t, ⟪Program.tab ntStep t 0, 0⟫⟫ := by
  simp [nt, ntProg, Program.eval_below]

private theorem prevNt (t a : V) (h : a < t) : nth (Program.tab ntStep t 0) a = nt a := by
  rw [Program.tab_entry _ _ _ _ h, unfoldNt]

private theorem ntStep_eval (t hist : V) :
    ntStep.eval ⟪t, ⟪hist, 0⟫⟫ =
      if cbit t = 1 then num (value t) else if (t - 1) % 4 = 0 then t
      else if (t - 1) % 4 = 1 then succ (nth hist ((t - 1) / 4))
      else if (t - 1) % 4 = 2 then Code.add (nth hist (π₁ ((t - 1) / 4))) (nth hist (π₂ ((t - 1) / 4)))
      else Code.mul (nth hist (π₁ ((t - 1) / 4))) (nth hist (π₂ ((t - 1) / 4))) := by
  simp [ntStep, Program.k, Program.acc, cbit, valueProg, value]

/-- A closed term is replaced by the numeral of its value. -/
theorem nt_closed {t : V} (h : ClosedTerm t) : nt t = num (value t) := by
  rw [unfoldNt, ntStep_eval, if_pos ((closed_iff_cbit t).mp h)]

@[simp] theorem nt_zero : nt (0 : V) = 0 := by
  rw [nt_closed closed_zero', val_zero]; simp [num]

@[simp] theorem nt_var (v : V) : nt (variableTerm v) = variableTerm v := by
  rw [unfoldNt, ntStep_eval, cbit_var, if_neg n0, var_pred]; simp

/-- An open successor keeps its symbol. -/
theorem nt_succ_open {u : V} (h : ¬ ClosedTerm (succ u)) : nt (succ u) = succ (nt u) := by
  have d : (succ u - 1) / 4 = u := by rw [succ_pred]; simpa using tag_div u 1 (by decide)
  have m : (succ u - 1) % 4 = 1 := by rw [succ_pred]; simp
  rw [unfoldNt, ntStep_eval, if_neg (fun e => h ((closed_iff_cbit _).mpr e)), m, if_neg n10, if_pos rfl, d,
    prevNt _ _ (lt_succT u)]

theorem nt_add_open {u w : V} (h : ¬ ClosedTerm (Code.add u w)) : nt (Code.add u w) = Code.add (nt u) (nt w) := by
  have d : (Code.add u w - 1) / 4 = ⟪u, w⟫ := by rw [add_pred]; simpa using tag_div ⟪u, w⟫ 2 (by decide)
  have m : (Code.add u w - 1) % 4 = 2 := by rw [add_pred]; simpa using tag_mod ⟪u, w⟫ 2 (by decide)
  rw [unfoldNt, ntStep_eval, if_neg (fun e => h ((closed_iff_cbit _).mpr e)), m, if_neg n20, if_neg n21, if_pos rfl,
    d, pi₁_pair, pi₂_pair, prevNt _ _ (lt_addL u w), prevNt _ _ (lt_addR u w)]

theorem nt_mul_open {u w : V} (h : ¬ ClosedTerm (Code.mul u w)) : nt (Code.mul u w) = Code.mul (nt u) (nt w) := by
  have d : (Code.mul u w - 1) / 4 = ⟪u, w⟫ := by rw [mul_pred]; simpa using tag_div ⟪u, w⟫ 3 (by decide)
  have m : (Code.mul u w - 1) % 4 = 3 := by rw [mul_pred]; simpa using tag_mod ⟪u, w⟫ 3 (by decide)
  rw [unfoldNt, ntStep_eval, if_neg (fun e => h ((closed_iff_cbit _).mpr e)), m, if_neg n30, if_neg n31, if_neg n32,
    d, pi₁_pair, pi₂_pair, prevNt _ _ (lt_mulL u w), prevNt _ _ (lt_mulR u w)]

/-! ### Term normalization: preservation, idempotence, congruence -/

/-- Normalization preserves values (variables have value `0` on both sides). -/
theorem value_nt : ∀ t : V, value (nt t) = value t := by
  apply paStrong
  · arith_def
  intro t ih
  by_cases hc : ClosedTerm t
  · rw [nt_closed hc, val_num]
  rcases termCases t with rfl | ⟨y, rfl⟩ | ⟨u, rfl⟩ | ⟨u, w, rfl⟩ | ⟨u, w, rfl⟩
  · exact absurd closed_zero' hc
  · rw [nt_var]
  · rw [nt_succ_open hc, val_succ, val_succ, ih u (lt_succT u)]
  · rw [nt_add_open hc, val_add, val_add, ih u (lt_addL u w), ih w (lt_addR u w)]
  · rw [nt_mul_open hc, val_mul, val_mul, ih u (lt_mulL u w), ih w (lt_mulR u w)]

/-- Normalization preserves closedness. -/
theorem closed_nt_iff : ∀ t : V, ClosedTerm (nt t) ↔ ClosedTerm t := by
  apply paStrong
  · unfold Code.ClosedTerm; arith_def
  intro t ih
  by_cases hc : ClosedTerm t
  · rw [nt_closed hc]; exact ⟨fun _ => hc, fun _ => num_closed _⟩
  rcases termCases t with rfl | ⟨y, rfl⟩ | ⟨u, rfl⟩ | ⟨u, w, rfl⟩ | ⟨u, w, rfl⟩
  · exact absurd closed_zero' hc
  · rw [nt_var]
  · rw [nt_succ_open hc, closed_succ_iff, closed_succ_iff, ih u (lt_succT u)]
  · rw [nt_add_open hc, closed_add_iff, closed_add_iff, ih u (lt_addL u w), ih w (lt_addR u w)]
  · rw [nt_mul_open hc, closed_mul_iff, closed_mul_iff, ih u (lt_mulL u w), ih w (lt_mulR u w)]

/-- Normalization preserves occurrences of each variable (`t[0/v] = t` says that `v` does
not occur in `t`). -/
theorem occurs_nt_iff (v : V) : ∀ t : V, replaceTerm v 0 (nt t) = nt t ↔ replaceTerm v 0 t = t := by
  apply paStrong
  · arith_def
  intro t ih
  by_cases hc : ClosedTerm t
  · rw [nt_closed hc, sub_num, hc v 0]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  rcases termCases t with rfl | ⟨y, rfl⟩ | ⟨u, rfl⟩ | ⟨u, w, rfl⟩ | ⟨u, w, rfl⟩
  · exact absurd closed_zero' hc
  · rw [nt_var]
  · rw [nt_succ_open hc, sub_succ, sub_succ]
    exact ⟨fun e => by rw [(ih u (lt_succT u)).mp (succ_inj e)],
      fun e => by rw [(ih u (lt_succT u)).mpr (succ_inj e)]⟩
  · rw [nt_add_open hc, Code.sub_add, Code.sub_add]
    exact ⟨fun e => by rw [(ih u (lt_addL u w)).mp (add_inj e).1, (ih w (lt_addR u w)).mp (add_inj e).2],
      fun e => by rw [(ih u (lt_addL u w)).mpr (add_inj e).1, (ih w (lt_addR u w)).mpr (add_inj e).2]⟩
  · rw [nt_mul_open hc, Code.sub_mul, Code.sub_mul]
    exact ⟨fun e => by rw [(ih u (lt_mulL u w)).mp (mul_inj e).1, (ih w (lt_mulR u w)).mp (mul_inj e).2],
      fun e => by rw [(ih u (lt_mulL u w)).mpr (mul_inj e).1, (ih w (lt_mulR u w)).mpr (mul_inj e).2]⟩

/-- **Idempotence** on terms. -/
theorem nt_nt : ∀ t : V, nt (nt t) = nt t := by
  apply paStrong
  · arith_def
  intro t ih
  by_cases hc : ClosedTerm t
  · rw [nt_closed hc, nt_closed (num_closed _), val_num]
  rcases termCases t with rfl | ⟨y, rfl⟩ | ⟨u, rfl⟩ | ⟨u, w, rfl⟩ | ⟨u, w, rfl⟩
  · exact absurd closed_zero' hc
  · rw [nt_var, nt_var]
  · have hc' : ¬ ClosedTerm (succ (nt u)) := by
      rw [closed_succ_iff, closed_nt_iff, ← closed_succ_iff]; exact hc
    rw [nt_succ_open hc, nt_succ_open hc', ih u (lt_succT u)]
  · have hc' : ¬ ClosedTerm (Code.add (nt u) (nt w)) := by
      rw [closed_add_iff, closed_nt_iff, closed_nt_iff, ← closed_add_iff]; exact hc
    rw [nt_add_open hc, nt_add_open hc', ih u (lt_addL u w), ih w (lt_addR u w)]
  · have hc' : ¬ ClosedTerm (Code.mul (nt u) (nt w)) := by
      rw [closed_mul_iff, closed_nt_iff, closed_nt_iff, ← closed_mul_iff]; exact hc
    rw [nt_mul_open hc, nt_mul_open hc', ih u (lt_mulL u w), ih w (lt_mulR u w)]

/-- The normalization of a compound term depends on its immediate subterms only through
their normalizations. -/
theorem nt_succ_nt (u : V) : nt (succ u) = nt (succ (nt u)) := by
  by_cases hc : ClosedTerm (succ u)
  · have hc' : ClosedTerm (succ (nt u)) := by rw [closed_succ_iff, closed_nt_iff, ← closed_succ_iff]; exact hc
    rw [nt_closed hc, nt_closed hc', val_succ, val_succ, value_nt]
  · have hc' : ¬ ClosedTerm (succ (nt u)) := by rw [closed_succ_iff, closed_nt_iff, ← closed_succ_iff]; exact hc
    rw [nt_succ_open hc, nt_succ_open hc', nt_nt]

theorem nt_add_nt (u w : V) : nt (Code.add u w) = nt (Code.add (nt u) (nt w)) := by
  have e : ClosedTerm (Code.add (nt u) (nt w)) ↔ ClosedTerm (Code.add u w) := by
    rw [closed_add_iff, closed_add_iff, closed_nt_iff, closed_nt_iff]
  by_cases hc : ClosedTerm (Code.add u w)
  · rw [nt_closed hc, nt_closed (e.mpr hc), val_add, val_add, value_nt, value_nt]
  · rw [nt_add_open hc, nt_add_open (fun h => hc (e.mp h)), nt_nt, nt_nt]

theorem nt_mul_nt (u w : V) : nt (Code.mul u w) = nt (Code.mul (nt u) (nt w)) := by
  have e : ClosedTerm (Code.mul (nt u) (nt w)) ↔ ClosedTerm (Code.mul u w) := by
    rw [closed_mul_iff, closed_mul_iff, closed_nt_iff, closed_nt_iff]
  by_cases hc : ClosedTerm (Code.mul u w)
  · rw [nt_closed hc, nt_closed (e.mpr hc), val_mul, val_mul, value_nt, value_nt]
  · rw [nt_mul_open hc, nt_mul_open (fun h => hc (e.mp h)), nt_nt, nt_nt]

/-! ### Term normalization and substitution of closed terms -/

/-- `N(N(t)[s/x]) = N(t[s/x])`. Closedness of `s` is not needed. -/
theorem nt_replaceTerm_nt (x s : V) :
    ∀ t : V, nt (replaceTerm x s (nt t)) = nt (replaceTerm x s t) := by
  apply paStrong
  · arith_def
  intro t ih
  by_cases hc : ClosedTerm t
  · rw [nt_closed hc, sub_num, hc x s, nt_closed hc, nt_closed (num_closed _), val_num]
  rcases termCases t with rfl | ⟨y, rfl⟩ | ⟨u, rfl⟩ | ⟨u, w, rfl⟩ | ⟨u, w, rfl⟩
  · exact absurd closed_zero' hc
  · rw [nt_var]
  · rw [nt_succ_open hc, sub_succ, sub_succ, nt_succ_nt, ih u (lt_succT u), ← nt_succ_nt]
  · rw [nt_add_open hc, Code.sub_add, Code.sub_add, nt_add_nt, ih u (lt_addL u w), ih w (lt_addR u w),
      ← nt_add_nt]
  · rw [nt_mul_open hc, Code.sub_mul, Code.sub_mul, nt_mul_nt, ih u (lt_mulL u w), ih w (lt_mulR u w),
      ← nt_mul_nt]

/-- `N(t[s/x]) = N(t[s'/x])` for closed `s, s'` with equal values. -/
theorem nt_replaceTerm_congr {x s s' : V} (hs : ClosedTerm s) (hs' : ClosedTerm s') (hv : value s = value s') :
    ∀ t : V, nt (replaceTerm x s t) = nt (replaceTerm x s' t) := by
  apply paStrong
  · arith_def
  intro t ih
  rcases termCases t with rfl | ⟨y, rfl⟩ | ⟨u, rfl⟩ | ⟨u, w, rfl⟩ | ⟨u, w, rfl⟩
  · simp
  · rw [sub_variableTerm, sub_variableTerm]
    split_ifs
    · rw [nt_closed hs, nt_closed hs', hv]
    · rfl
  · rw [sub_succ, sub_succ, nt_succ_nt, ih u (lt_succT u), ← nt_succ_nt]
  · rw [Code.sub_add, Code.sub_add, nt_add_nt, ih u (lt_addL u w), ih w (lt_addR u w), ← nt_add_nt]
  · rw [Code.sub_mul, Code.sub_mul, nt_mul_nt, ih u (lt_mulL u w), ih w (lt_mulR u w), ← nt_mul_nt]

/-! ### Formula normalization: clauses -/

private theorem unfoldNf (f : V) : nf f = nfStep.eval ⟪f, ⟪Program.tab nfStep f 0, 0⟫⟫ := by
  simp [nf, nfProg, Program.eval_below]

private theorem prevNf (f a : V) (h : a < f) : nth (Program.tab nfStep f 0) a = nf a := by
  rw [Program.tab_entry _ _ _ _ h, unfoldNf]

private theorem nfStep_eval (f hist : V) :
    nfStep.eval ⟪f, ⟪hist, 0⟫⟫ =
      if f % 4 = 0 then eqn (nt (π₁ (f / 4))) (nt (π₂ (f / 4)))
      else if f % 4 = 1 then Code.neg (nth hist (f / 4))
      else if f % 4 = 2 then Code.and (nth hist (π₁ (f / 4))) (nth hist (π₂ (f / 4)))
      else allQ (π₁ (f / 4)) (nth hist (π₂ (f / 4))) := by
  simp [nfStep, Program.k, Program.acc, nt]

@[simp] theorem nf_eqn (t u : V) : nf (eqn t u) = eqn (nt t) (nt u) := by
  have d : (eqn t u) / 4 = ⟪t, u⟫ := by simp [eqn]
  have m : (eqn t u) % 4 = 0 := by simp [eqn]
  rw [unfoldNf, nfStep_eval, if_pos m, d, pi₁_pair, pi₂_pair]

@[simp] theorem nf_neg (p : V) : nf (Code.neg p) = Code.neg (nf p) := by
  have d : (Code.neg p) / 4 = p := by simpa [Code.neg] using tag_div p 1 (by decide)
  have m : (Code.neg p) % 4 = 1 := by simp [Code.neg]
  rw [unfoldNf, nfStep_eval, m, if_neg n10, if_pos rfl, d, prevNf _ _ (lt_negF p)]

@[simp] theorem nf_and (p q : V) : nf (Code.and p q) = Code.and (nf p) (nf q) := by
  have d : (Code.and p q) / 4 = ⟪p, q⟫ := by simpa [Code.and] using tag_div ⟪p, q⟫ 2 (by decide)
  have m : (Code.and p q) % 4 = 2 := by simpa [Code.and] using tag_mod ⟪p, q⟫ 2 (by decide)
  rw [unfoldNf, nfStep_eval, m, if_neg n20, if_neg n21, if_pos rfl, d, pi₁_pair, pi₂_pair,
    prevNf _ _ (lt_andL p q), prevNf _ _ (lt_andR p q)]

@[simp] theorem nf_allQ (v p : V) : nf (allQ v p) = allQ v (nf p) := by
  have d : (allQ v p) / 4 = ⟪v, p⟫ := by simpa [allQ] using tag_div ⟪v, p⟫ 3 (by decide)
  have m : (allQ v p) % 4 = 3 := by simpa [allQ] using tag_mod ⟪v, p⟫ 3 (by decide)
  rw [unfoldNf, nfStep_eval, m, if_neg n30, if_neg n31, if_neg n32, d, pi₁_pair, pi₂_pair,
    prevNf _ _ (lt_allQF v p)]

/-- Commutation with the derived connectives and the existential quantifier. -/
@[simp] theorem nf_or (p q : V) : nf (Code.or p q) = Code.or (nf p) (nf q) := by
  simp [Code.or, Sequent.Connectives.or, Code.conn]
@[simp] theorem nf_imp (p q : V) : nf (Code.imp p q) = Code.imp (nf p) (nf q) := by
  simp [Code.imp, Sequent.Connectives.imp, Code.conn]
@[simp] theorem nf_iff (p q : V) : nf (Code.iffCode p q) = Code.iffCode (nf p) (nf q) := by
  simp [Code.iffCode, Sequent.Connectives.iff, Sequent.Connectives.imp, Code.conn]
@[simp] theorem nf_exQ (v p : V) : nf (exQ v p) = exQ v (nf p) := by simp [exQ]

/-! ### Formula normalization: tree, free variables, sentencehood, idempotence -/

/-- **Logical tree.** `sk(N θ) = sk θ`. -/
theorem sk_nf : ∀ f : V, sk (nf f) = sk f := by
  apply paStrong
  · arith_def
  intro f ih
  rcases formulaCases f with ⟨a, b, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨y, p, rfl⟩
  · simp
  · simp [ih p (lt_negF p)]
  · simp [ih p (lt_andL p q), ih q (lt_andR p q)]
  · simp [ih p (lt_allQF y p)]

/-- Normalization preserves which variables occur free. -/
theorem replace_nf_iff (v : V) : ∀ f : V, replace v 0 (nf f) = nf f ↔ replace v 0 f = f := by
  apply paStrong
  · arith_def
  intro f ih
  rcases formulaCases f with ⟨a, b, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨y, p, rfl⟩
  · rw [nf_eqn, sub_eqn, sub_eqn]
    constructor
    · intro e; rw [(occurs_nt_iff v a).mp (eqn_inj e).1, (occurs_nt_iff v b).mp (eqn_inj e).2]
    · intro e; rw [(occurs_nt_iff v a).mpr (eqn_inj e).1, (occurs_nt_iff v b).mpr (eqn_inj e).2]
  · rw [nf_neg, Code.sub_neg, Code.sub_neg]
    exact ⟨fun e => by rw [(ih p (lt_negF p)).mp (neg_inj e)], fun e => by rw [(ih p (lt_negF p)).mpr (neg_inj e)]⟩
  · rw [nf_and, sub_and, sub_and]
    exact ⟨fun e => by rw [(ih p (lt_andL p q)).mp (and_inj e).1, (ih q (lt_andR p q)).mp (and_inj e).2],
      fun e => by rw [(ih p (lt_andL p q)).mpr (and_inj e).1, (ih q (lt_andR p q)).mpr (and_inj e).2]⟩
  · rw [nf_allQ, sub_allQ, sub_allQ]
    split_ifs
    · simp
    · exact ⟨fun e => by rw [(ih p (lt_allQF y p)).mp (allQ_inj e).2],
        fun e => by rw [(ih p (lt_allQF y p)).mpr (allQ_inj e).2]⟩

/-- **Free variables.** `FV(N θ) = FV(θ)`. -/
theorem freeIn_nf_iff (v f : V) : FreeIn v (nf f) ↔ FreeIn v f := by
  rw [freeIn_iff_zero, freeIn_iff_zero, not_iff_not]; exact replace_nf_iff v f

/-- **Sentencehood.** `Sent(N θ) ↔ Sent(θ)`. -/
theorem sent_nf_iff (f : V) : Sent (nf f) ↔ Sent f := by
  rw [sent_iff_not_freeIn, sent_iff_not_freeIn]; simp only [freeIn_nf_iff]

/-- **Idempotence.** `N(N θ) = N θ`. -/
theorem nf_nf : ∀ f : V, nf (nf f) = nf f := by
  apply paStrong
  · arith_def
  intro f ih
  rcases formulaCases f with ⟨a, b, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨y, p, rfl⟩
  · simp [nt_nt]
  · simp [ih p (lt_negF p)]
  · simp [ih p (lt_andL p q), ih q (lt_andR p q)]
  · simp [ih p (lt_allQF y p)]

/-! ### The substitution identities -/

/-- **The display of the paper**: `N(N(θ)[t/v]) = N(θ[t/v])`. The paper states it for closed
`t`; the proof does not use closedness. At a binder for `v` the substitution stops on both
sides and idempotence closes the case. -/
theorem nf_replace_nf (v t : V) : ∀ f : V, nf (replace v t (nf f)) = nf (replace v t f) := by
  apply paStrong
  · arith_def
  intro f ih
  rcases formulaCases f with ⟨a, b, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨y, p, rfl⟩
  · rw [nf_eqn, sub_eqn, sub_eqn, nf_eqn, nf_eqn, nt_replaceTerm_nt, nt_replaceTerm_nt]
  · rw [nf_neg, Code.sub_neg, Code.sub_neg, nf_neg, nf_neg, ih p (lt_negF p)]
  · rw [nf_and, sub_and, sub_and, nf_and, nf_and, ih p (lt_andL p q), ih q (lt_andR p q)]
  · rw [nf_allQ, sub_allQ, sub_allQ]
    split_ifs
    · rw [nf_allQ, nf_allQ, nf_nf]
    · rw [nf_allQ, nf_allQ, ih p (lt_allQF y p)]

/-- `N(θ[s/v]) = N(θ[t/v])` for closed `s, t` with `s° = t°`. -/
theorem nf_replace_congr {v s t : V} (hs : ClosedTerm s) (ht : ClosedTerm t) (hv : value s = value t) :
    ∀ f : V, nf (replace v s f) = nf (replace v t f) := by
  apply paStrong
  · arith_def
  intro f ih
  rcases formulaCases f with ⟨a, b, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨y, p, rfl⟩
  · rw [sub_eqn, sub_eqn, nf_eqn, nf_eqn, nt_replaceTerm_congr hs ht hv, nt_replaceTerm_congr hs ht hv b]
  · rw [Code.sub_neg, Code.sub_neg, nf_neg, nf_neg, ih p (lt_negF p)]
  · rw [sub_and, sub_and, nf_and, nf_and, ih p (lt_andL p q), ih q (lt_andR p q)]
  · rw [sub_allQ, sub_allQ]
    split_ifs
    · rfl
    · rw [nf_allQ, nf_allQ, ih p (lt_allQF y p)]

/-! ### Simultaneous substitution: second proof, by induction on the internal length -/

/-- Two tuples whose first `n` entries are pairwise closed with equal values. -/
def EqValUpTo (n ss ts : V) : Prop :=
  ∀ i < n, ClosedTerm (nth ss i) ∧ ClosedTerm (nth ts i) ∧ value (nth ss i) = value (nth ts i)

/-- `N(θ[s⃗/x⃗]) = N(θ[t⃗/x⃗])`, by induction on the internal length `n`, from the
single-substitution identities. -/
theorem nf_simulUpTo_congr (xs ss ts f : V) : ∀ n : V, EqValUpTo n ss ts →
    nf (simulUpTo n xs ss f) = nf (simulUpTo n xs ts f) := by
  intro n
  induction n using paInd
  · unfold EqValUpTo Code.ClosedTerm; arith_def
  case z => intro _; simp
  case step n ih =>
    intro h
    obtain ⟨c1, c2, hv⟩ := h n (by simp)
    rw [simulUpTo_succ, simulUpTo_succ, ← nf_replace_nf,
      ih (fun i hi => h i (lt_trans hi (by simp))), nf_replace_nf, nf_replace_congr c1 c2 hv]

/-! ### Simultaneous substitution: the paper's proof, by induction on the formula -/

/-- A variable after the simultaneous substitution: either untouched (not among the first
`n` variables) or replaced by the entry at a common position of both term lists. -/
theorem simulTerm_var_cases (xs ss ts y : V) : ∀ n : V, EqValUpTo n ss ts →
    (simulTermUpTo n xs ss (variableTerm y) = variableTerm y ∧
      simulTermUpTo n xs ts (variableTerm y) = variableTerm y) ∨
    (∃ i < n, simulTermUpTo n xs ss (variableTerm y) = nth ss i ∧
      simulTermUpTo n xs ts (variableTerm y) = nth ts i) := by
  intro n
  induction n using paInd
  · unfold EqValUpTo Code.ClosedTerm; arith_def
  case z => intro _; left; simp
  case step n ih =>
    intro h
    obtain ⟨c1, c2, -⟩ := h n (by simp)
    rw [simulTermUpTo_succ, simulTermUpTo_succ]
    rcases ih (fun i hi => h i (lt_trans hi (by simp))) with ⟨e1, e2⟩ | ⟨i, hi, e1, e2⟩
    · rw [e1, e2, sub_variableTerm, sub_variableTerm]
      by_cases e : y = nth xs n
      · right; exact ⟨n, by simp, by rw [if_pos e], by rw [if_pos e]⟩
      · left; rw [if_neg e, if_neg e]; exact ⟨rfl, rfl⟩
    · right
      obtain ⟨d1, d2, -⟩ := h i (lt_trans hi (by simp))
      exact ⟨i, lt_trans hi (by simp), by rw [e1, d1], by rw [e2, d2]⟩

/-- The term identity: `N(t[s⃗/x⃗]) = N(t[t⃗/x⃗])` (induction on the term). -/
theorem nt_simulTerm_congr {xs ss ts n : V} (h : EqValUpTo n ss ts) :
    ∀ a : V, nt (simulTermUpTo n xs ss a) = nt (simulTermUpTo n xs ts a) := by
  apply paStrong
  · unfold nt simulTermUpTo; arith_def
  intro a ih
  rcases termCases a with rfl | ⟨y, rfl⟩ | ⟨u, rfl⟩ | ⟨u, w, rfl⟩ | ⟨u, w, rfl⟩
  · rw [simulTerm_closed _ _ closed_zero', simulTerm_closed _ _ closed_zero']
  · rcases simulTerm_var_cases xs ss ts y n h with ⟨e1, e2⟩ | ⟨i, hi, e1, e2⟩
    · rw [e1, e2]
    · obtain ⟨c1, c2, hv⟩ := h i hi
      rw [e1, e2, nt_closed c1, nt_closed c2, hv]
  · rw [simulTerm_succ, simulTerm_succ, nt_succ_nt, ih u (lt_succT u), ← nt_succ_nt]
  · rw [simulTerm_add, simulTerm_add, nt_add_nt, ih u (lt_addL u w), ih w (lt_addR u w), ← nt_add_nt]
  · rw [simulTerm_mul, simulTerm_mul, nt_mul_nt, ih u (lt_mulL u w), ih w (lt_mulR u w), ← nt_mul_nt]

/-- The deleted variable list does not depend on the term list. -/
theorem delX_indep (y xs ss ts : V) : ∀ n : V, delX y n xs ss = delX y n xs ts := by
  intro n
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih => rw [delX_succ, delX_succ, ih]

/-- The two deleted term lists stay aligned: their `j`-th entries come from a common
position `i < n` of the original lists. -/
theorem delT_pair_spec (y xs ss ts : V) : ∀ n : V, ∀ j < len (delX y n xs ss),
    ∃ i < n, nth (delT y n xs ss) j = nth ss i ∧ nth (delT y n xs ts) j = nth ts i := by
  intro n
  induction n using paInd
  · arith_def
  case z => intro j hj; simp at hj
  case step n ih =>
    intro j hj
    have lt1 : n < n + 1 := by simp
    have hl := len_delX_eq y xs ss n
    have hl' : len (delX y n xs ss) = len (delT y n xs ts) := by
      rw [delX_indep y xs ss ts n]; exact len_delX_eq y xs ts n
    rw [delX_succ] at hj
    by_cases e : nth xs n = y
    · rw [if_pos e] at hj
      obtain ⟨i, hi, h1, h2⟩ := ih j hj
      exact ⟨i, lt_trans hi lt1, by rw [delT_succ, if_pos e]; exact h1, by rw [delT_succ, if_pos e]; exact h2⟩
    · rw [if_neg e, len_concat] at hj
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with l | rfl
      · obtain ⟨i, hi, h1, h2⟩ := ih j l
        exact ⟨i, lt_trans hi lt1,
          by rw [delT_succ, if_neg e, concat_nth_lt _ _ (hl ▸ l)]; exact h1,
          by rw [delT_succ, if_neg e, concat_nth_lt _ _ (hl' ▸ l)]; exact h2⟩
      · exact ⟨n, lt1, by rw [delT_succ, if_neg e, hl, concat_nth_len],
          by rw [delT_succ, if_neg e, hl', concat_nth_len]⟩

/-- **The binder.** Normalizing after a simultaneous substitution into `∀y q` is `∀y` of
the normalization after the substitution of the lists with `y` removed. -/
theorem nf_simul_allQ (y q xs ts n : V) :
    nf (simulUpTo n xs ts (allQ y q)) = allQ y (nf (simul (delX y n xs ts) (delT y n xs ts) q)) := by
  rw [simul_allQ_del, nf_allQ]

/-- The deleted lists inherit the hypothesis. -/
theorem eqVal_del {y xs ss ts n : V} (h : EqValUpTo n ss ts) :
    EqValUpTo (len (delX y n xs ss)) (delT y n xs ss) (delT y n xs ts) := by
  intro j hj
  obtain ⟨i, hi, h1, h2⟩ := delT_pair_spec y xs ss ts n j hj
  rw [h1, h2]; exact h i hi

/-- The hypothesis with the closedness bit in place of `ClosedTerm` (an arithmetic
predicate of the same form, used as the induction formula below). -/
theorem eqVal_iff_cbit (n ss ts : V) : EqValUpTo n ss ts ↔
    ∀ i < n, cbit (nth ss i) = 1 ∧ cbit (nth ts i) = 1 ∧ value (nth ss i) = value (nth ts i) := by
  unfold EqValUpTo; simp only [closed_iff_cbit]

/-- **Simultaneous substitution of equal-valued closed tuples** (any internal length):
`N(θ[s⃗/x⃗]) = N(θ[t⃗/x⃗])`, by induction on the formula as in the paper. -/
theorem nf_simul_congr (f : V) : ∀ n xs ss ts : V, EqValUpTo n ss ts →
    nf (simulUpTo n xs ss f) = nf (simulUpTo n xs ts f) := by
  have key : ∀ f : V, ∀ n xs ss ts : V,
      (∀ i < n, cbit (nth ss i) = 1 ∧ cbit (nth ts i) = 1 ∧ value (nth ss i) = value (nth ts i)) →
      nf (simulUpTo n xs ss f) = nf (simulUpTo n xs ts f) := by
    apply paStrong
    · arith_def
    intro f ih n xs ss ts h'
    have h := (eqVal_iff_cbit n ss ts).mpr h'
    rcases formulaCases f with ⟨a, b, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨y, p, rfl⟩
    · rw [simul_eqn, simul_eqn, nf_eqn, nf_eqn, nt_simulTerm_congr h a, nt_simulTerm_congr h b]
    · rw [simul_neg, simul_neg, nf_neg, nf_neg, ih p (lt_negF p) n xs ss ts h']
    · rw [simul_and, simul_and, nf_and, nf_and, ih p (lt_andL p q) n xs ss ts h',
        ih q (lt_andR p q) n xs ss ts h']
    · rw [nf_simul_allQ, nf_simul_allQ, delX_indep y xs ts ss n]
      unfold simul
      rw [ih p (lt_allQF y p) _ _ _ _ ((eqVal_iff_cbit _ _ _).mp (eqVal_del h))]
  intro n xs ss ts h
  exact key f n xs ss ts ((eqVal_iff_cbit n ss ts).mp h)

/-- The same for the full lists (`simul` substitutes along `len xs`). -/
theorem nf_simul_congr_list {xs ss ts : V} (h : EqValUpTo (len xs) ss ts) (f : V) :
    nf (simul xs ss f) = nf (simul xs ts f) :=
  nf_simul_congr f (len xs) xs ss ts h

end PropSnd.Witness
