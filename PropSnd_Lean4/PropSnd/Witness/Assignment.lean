import PropSnd.Witness.Normalize

/-!
# Round 6 (N8, syntax): canonical assignments, closing, and the closing identities

Paper 3, §"Truth and satisfaction" (proof of Theorem `sat`). Everything is in an arbitrary
model `V` of PA, for internal formula codes and internal assignments of any length.

**Free-variable list.** `fvl φ` is the internal list of the free variables of `φ` in
increasing order of variable index (`fvl_mem`, `fvl_strict`): the filter of
`v < φ` by `FreeIn v φ` (`FreeIn v φ → v < φ`, `freeIn_lt`). It depends only on the set
of free variables (`fvl_congr`); in particular `fvl(¬p) = fvl(p)`.

**Assignments.** As in the paper, an assignment to `φ` is coded canonically by the list
of its values in order of variable index: an assignment with domain exactly `FV(φ)` is
an internal list `α` with `len α = len (fvl φ)` (every number is a list, `nth_ext`). For
the clauses we use *environments*: internal lists of pairs `⟪v, a⟫`, read by `lookupE`
(the last pair with first entry `v` wins; `0` if there is none).
* `zipEnv xs α` pairs the variables `xs` with the values `α`; for the canonical
  assignment `zipEnv (fvl φ) α` the lookup at `(fvl φ)_i` is `α_i` (`lookup_zip`).
* `restr env ys` is the value list of `env` on the variables `ys` (restriction);
  `concat env ⟪v, a⟫` is the extension by `v ↦ a` (`lookupE_concat`).
* `tvalE env t` is the value of the term `t` under `env` (a course-of-values recursion,
  variables read by `lookupE`); `tvalE_congr`: it depends only on the variables of `t`.

**Closing.** `numList α` is the list of numerals `ᾱ_i`; `close φ α` is the simultaneous
substitution `φ[ᾱ / fvl φ]` of round 4.
* `value_simulTerm` (closing a term preserves its assigned value):
  `value(t[ᾱ/x⃗]) = tvalE (zipEnv x⃗ α) t` for distinct `x⃗`.
* `simul_ext`: two simultaneous substitutions of closed terms for distinct variables
  agree literally when, at every free variable of `φ`, both leave it alone or both
  replace it by the same term. Induction on the formula; at a binder the bound variable
  is deleted from both lists (round 5, `simul_allQ_del`).
* The closing identities used for the clauses: `close_eqn`, `close_neg`, `close_and`
  (restriction to the free variables of each conjunct) and `close_allQ` (closing the
  other free variables of `θ` and then substituting `ā` for `v` gives exactly
  `close θ ((α ∪ {(v,a)}) ↾ FV(θ))`; vacuous binders included).

All inductions are PA inductions on codes or list positions, for arithmetic predicates.
-/

namespace PropSnd.Witness
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Hilbert.Simul
open Code

open private lt_succT lt_addL lt_addR lt_mulL lt_mulR lt_negF lt_andL lt_andR lt_allQF
  n10 n20 n21 n30 n31 n32 var_pred succ_pred add_pred mul_pred var_pos succ_pos add_pos mul_pos
  from PropSnd.Witness.Normalize

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-! ### Programs -/

section programs
open Program

/-- Free-variable filter: append `k` when `k` is free in the parameter. -/
def fvlStep : Program := condEq (Program.replace k zero par) par acc (snoc acc k)
/-- Input `⟪n, φ⟫`. -/
def fvlProg : Program := recN zero fvlStep

/-- Lookup step on the parameter `⟪env, w⟫`: the last pair with first entry `w` wins. -/
def lookupStep : Program :=
  condEq (fst (entry (fst par) k)) (snd par) (snd (entry (fst par) k)) acc
/-- Input `⟪n, ⟪env, w⟫⟫`. -/
def lookupProg : Program := recN zero lookupStep
/-- Input `⟪env, w⟫`. -/
def lookupP : Program := call lookupProg (pair (length (fst arg)) arg)

/-- Restriction: entry `k` is the lookup of `ys_k`; parameter `⟪env, ys⟫`. -/
def restrStep : Program := call lookupP (pair (fst par) (entry (snd par) k))
/-- Pairing of variables and values; parameter `⟪xs, α⟫`. -/
def zipStep : Program := pair (entry (fst par) k) (entry (snd par) k)
/-- Numerals of a value list; parameter `α`. -/
def numStep : Program := Program.num (entry par k)

/-- Term value under an environment (parameter `env`). -/
def tvalStep : Program :=
  let u := minus k one
  let d := quot u (constant 4)
  let m := modulo u (constant 4)
  condEq k zero zero <| condEq m zero (call lookupP (pair par d)) <|
    condEq m one (plus (entry acc d) one) <|
    condEq m (constant 2) (plus (entry acc (fst d)) (entry acc (snd d)))
      (times (entry acc (fst d)) (entry acc (snd d)))

/-- Input `⟪env, t⟫`. -/
def tvalProg : Program := byCode tvalStep (snd arg) (fst arg)

end programs

/-- The free variables of `φ` below `n`, in increasing order. -/
noncomputable def fvlUpTo (n f : V) : V := fvlProg.eval ⟪n, f⟫
/-- **The free-variable list** of `φ`, in increasing order of variable index. -/
noncomputable def fvl (f : V) : V := fvlUpTo f f

noncomputable def lookupUpTo (n env w : V) : V := lookupProg.eval ⟪n, ⟪env, w⟫⟫
/-- The value of the variable `w` in the environment `env`. -/
noncomputable def lookupE (env w : V) : V := lookupUpTo (len env) env w

/-- The values of `env` at the variables `ys`. -/
noncomputable def restr (env ys : V) : V := Program.tab restrStep (len ys) ⟪env, ys⟫
/-- The environment pairing `xs_i` with `α_i`. -/
noncomputable def zipEnv (xs α : V) : V := Program.tab zipStep (len xs) ⟪xs, α⟫
/-- The numerals of the values `α`. -/
noncomputable def numList (α : V) : V := Program.tab numStep (len α) α
/-- The value of the term `t` under `env`. -/
noncomputable def tvalE (env t : V) : V := tvalProg.eval ⟪env, t⟫

/-- **Closing**: `c(φ, α) = φ[ᾱ / fvl φ]`. -/
noncomputable def close (f α : V) : V := simul (fvl f) (numList α) f

instance fvlUpToDef : Language.DefinableFunction₂ ℒₒᵣ (fvlUpTo (V := V)) := by
  unfold fvlUpTo; arith_def
instance fvlDef : Language.DefinableFunction₁ ℒₒᵣ (fvl (V := V)) := by unfold fvl; arith_def
instance lookupUpToDef : Language.DefinableFunction₃ ℒₒᵣ (lookupUpTo (V := V)) := by
  unfold lookupUpTo; arith_def
instance lookupEDef : Language.DefinableFunction₂ ℒₒᵣ (lookupE (V := V)) := by unfold lookupE; arith_def
instance restrDef : Language.DefinableFunction₂ ℒₒᵣ (restr (V := V)) := by unfold restr; arith_def
instance zipEnvDef : Language.DefinableFunction₂ ℒₒᵣ (zipEnv (V := V)) := by unfold zipEnv; arith_def
instance numListDef : Language.DefinableFunction₁ ℒₒᵣ (numList (V := V)) := by unfold numList; arith_def
instance tvalEDef : Language.DefinableFunction₂ ℒₒᵣ (tvalE (V := V)) := by unfold tvalE; arith_def
instance closeDef : Language.DefinableFunction₂ ℒₒᵣ (close (V := V)) := by
  unfold close simul; arith_def

theorem eval_lookupP (env w : V) : lookupP.eval ⟪env, w⟫ = lookupE env w := by
  simp [lookupP, lookupE, lookupUpTo]

/-! ### Free variables are below the code -/

private theorem le_eqnL (a b : V) : a ≤ eqn a b := by
  unfold eqn
  exact (le_pair_left a b).trans (le_mul_of_one_le_right (zero_le _) (by
    exact_mod_cast (by decide : (1:ℕ) ≤ 4)))
private theorem le_eqnR (a b : V) : b ≤ eqn a b := by
  unfold eqn
  exact (le_pair_right a b).trans (le_mul_of_one_le_right (zero_le _) (by
    exact_mod_cast (by decide : (1:ℕ) ≤ 4)))

private theorem replaceTerm_small (v r : V) : ∀ t : V, t < variableTerm v → replaceTerm v r t = t := by
  apply paStrong
  · arith_def
  intro t ih ht
  rcases termCases t with rfl | ⟨y, rfl⟩ | ⟨u, rfl⟩ | ⟨u, w, rfl⟩ | ⟨u, w, rfl⟩
  · exact sub_zero v r
  · rw [sub_variableTerm, if_neg]
    rintro rfl; exact _root_.lt_irrefl _ ht
  · rw [sub_succ, ih u (lt_succT u) ((lt_succT u).trans ht)]
  · rw [Code.sub_add, ih u (lt_addL u w) ((lt_addL u w).trans ht), ih w (lt_addR u w) ((lt_addR u w).trans ht)]
  · rw [Code.sub_mul, ih u (lt_mulL u w) ((lt_mulL u w).trans ht), ih w (lt_mulR u w) ((lt_mulR u w).trans ht)]

private theorem replace_small (v r : V) : ∀ f : V, f < variableTerm v → replace v r f = f := by
  apply paStrong
  · arith_def
  intro f ih hf
  rcases formulaCases f with ⟨a, b, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨y, p, rfl⟩
  · rw [sub_eqn, replaceTerm_small v r a ((le_eqnL a b).trans_lt hf),
      replaceTerm_small v r b ((le_eqnR a b).trans_lt hf)]
  · rw [Code.sub_neg, ih p (lt_negF p) ((lt_negF p).trans hf)]
  · rw [sub_and, ih p (lt_andL p q) ((lt_andL p q).trans hf), ih q (lt_andR p q) ((lt_andR p q).trans hf)]
  · rw [sub_allQ]
    split_ifs
    · rfl
    · rw [ih p (lt_allQF y p) ((lt_allQF y p).trans hf)]

private theorem lt_variableTerm (v : V) : v < variableTerm v := by
  unfold variableTerm
  exact lt_succ_iff_le.mpr (le_mul_of_one_le_right (zero_le _) (by exact_mod_cast (by decide : (1:ℕ) ≤ 4)))

/-- A free variable of `φ` is below the code of `φ`. -/
theorem freeIn_lt {v f : V} (h : FreeIn v f) : v < f := by
  by_contra hn
  obtain ⟨r, hr⟩ := h
  exact hr (replace_small v r f ((not_lt.mp hn).trans_lt (lt_variableTerm v)))

/-! ### The free-variable list -/

@[simp] theorem fvlUpTo_zero (f : V) : fvlUpTo 0 f = 0 := by simp [fvlUpTo, fvlProg]

theorem fvlUpTo_succ (n f : V) :
    fvlUpTo (n + 1) f = if replace n 0 f = f then fvlUpTo n f else concat (fvlUpTo n f) n := by
  unfold fvlUpTo fvlProg; rw [Program.eval_rec_succ]
  simp [fvlStep, Program.k, Program.acc, Program.par]

theorem fvlUpTo_succ_free {n f : V} (h : FreeIn n f) : fvlUpTo (n + 1) f = concat (fvlUpTo n f) n := by
  rw [fvlUpTo_succ, if_neg ((freeIn_iff_zero n f).mp h)]

theorem fvlUpTo_succ_not {n f : V} (h : ¬ FreeIn n f) : fvlUpTo (n + 1) f = fvlUpTo n f := by
  rw [fvlUpTo_succ, if_pos (not_not.mp (mt (freeIn_iff_zero n f).mpr h))]

/-- Entries are below the bound, in strictly increasing order. -/
theorem fvlUpTo_sorted (f : V) : ∀ n : V, (∀ i < len (fvlUpTo n f), nth (fvlUpTo n f) i < n) ∧
    ∀ i < len (fvlUpTo n f), ∀ j < len (fvlUpTo n f), i < j → nth (fvlUpTo n f) i < nth (fvlUpTo n f) j := by
  intro n
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih =>
    obtain ⟨h1, h2⟩ := ih
    by_cases hf : FreeIn n f
    · rw [fvlUpTo_succ_free hf, len_concat]
      refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
      · rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with l | rfl
        · rw [concat_nth_lt _ _ l]; exact lt_trans (h1 i l) (by simp)
        · rw [concat_nth_len]; simp
      · have il : i < len (fvlUpTo n f) := lt_of_lt_of_le hij (lt_succ_iff_le.mp hj)
        rw [concat_nth_lt _ _ il]
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with l | rfl
        · rw [concat_nth_lt _ _ l]; exact h2 i il j l hij
        · rw [concat_nth_len]; exact h1 i il
    · rw [fvlUpTo_succ_not hf]
      exact ⟨fun i hi => lt_trans (h1 i hi) (by simp), h2⟩

/-- Membership: the entries of `fvlUpTo n φ` are exactly the free variables below `n`. -/
theorem fvlUpTo_mem (f v : V) : ∀ n : V,
    (∃ i < len (fvlUpTo n f), nth (fvlUpTo n f) i = v) ↔ v < n ∧ FreeIn v f := by
  intro n
  induction n using paInd
  · simp only [freeIn_iff_zero]; arith_def
  case z => simp
  case step n ih =>
    by_cases hf : FreeIn n f
    · rw [fvlUpTo_succ_free hf, len_concat]
      constructor
      · rintro ⟨i, hi, e⟩
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with l | rfl
        · rw [concat_nth_lt _ _ l] at e
          obtain ⟨h1, h2⟩ := ih.mp ⟨i, l, e⟩
          exact ⟨lt_trans h1 (by simp), h2⟩
        · rw [concat_nth_len] at e; subst e; exact ⟨by simp, hf⟩
      · rintro ⟨hv, hvf⟩
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hv) with l | rfl
        · obtain ⟨i, hi, e⟩ := ih.mpr ⟨l, hvf⟩
          exact ⟨i, lt_trans hi (by simp), by rw [concat_nth_lt _ _ hi]; exact e⟩
        · exact ⟨len (fvlUpTo v f), by simp, by rw [concat_nth_len]⟩
    · rw [fvlUpTo_succ_not hf, ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨lt_trans h1 (by simp), h2⟩
      · rintro ⟨h1, h2⟩
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp h1) with l | rfl
        · exact ⟨l, h2⟩
        · exact absurd h2 hf

theorem fvl_mem (f v : V) : (∃ i < len (fvl f), nth (fvl f) i = v) ↔ FreeIn v f := by
  unfold fvl
  rw [fvlUpTo_mem]
  exact ⟨fun h => h.2, fun h => ⟨freeIn_lt h, h⟩⟩

theorem fvl_strict (f : V) : ∀ i < len (fvl f), ∀ j < len (fvl f), i < j → nth (fvl f) i < nth (fvl f) j :=
  (fvlUpTo_sorted f f).2

theorem fvl_distinct (f : V) : DistinctUpTo (len (fvl f)) (fvl f) := by
  intro i hi j hj e
  rcases lt_trichotomy i j with l | rfl | l
  · exact absurd e (ne_of_lt (fvl_strict f i hi j hj l))
  · rfl
  · exact absurd e.symm (ne_of_lt (fvl_strict f j hj i hi l))

theorem fvl_free {f i : V} (hi : i < len (fvl f)) : FreeIn (nth (fvl f) i) f :=
  (fvl_mem f _).mp ⟨i, hi, rfl⟩

private theorem fvlUpTo_stable (f : V) : ∀ m : V, fvlUpTo (f + m) f = fvl f := by
  intro m
  induction m using paInd
  · arith_def
  case z => simp [fvl]
  case step m ih =>
    rw [← add_assoc, fvlUpTo_succ_not (fun h => absurd (freeIn_lt h) (by simp)), ih]

private theorem fvlUpTo_congr {f g : V} (h : ∀ v, FreeIn v f ↔ FreeIn v g) :
    ∀ n : V, fvlUpTo n f = fvlUpTo n g := by
  intro n
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih =>
    by_cases hf : FreeIn n f
    · rw [fvlUpTo_succ_free hf, fvlUpTo_succ_free ((h n).mp hf), ih]
    · rw [fvlUpTo_succ_not hf, fvlUpTo_succ_not (fun h' => hf ((h n).mpr h')), ih]

/-- The free-variable list depends only on the set of free variables. -/
theorem fvl_congr {f g : V} (h : ∀ v, FreeIn v f ↔ FreeIn v g) : fvl f = fvl g := by
  rw [← fvlUpTo_stable f g, fvlUpTo_congr h, add_comm, fvlUpTo_stable g f]

theorem freeIn_neg_iff (v p : V) : FreeIn v (Code.neg p) ↔ FreeIn v p := by
  rw [freeIn_iff_zero, freeIn_iff_zero, Code.sub_neg]
  exact not_congr ⟨neg_inj, fun e => by rw [e]⟩

@[simp] theorem fvl_neg (p : V) : fvl (Code.neg p) = fvl p := fvl_congr (fun v => freeIn_neg_iff v p)

theorem freeIn_and_iff (v p q : V) : FreeIn v (Code.and p q) ↔ FreeIn v p ∨ FreeIn v q := by
  rw [freeIn_iff_zero, freeIn_iff_zero, freeIn_iff_zero, sub_and]
  constructor
  · intro h; by_contra hn; push_neg at hn; exact h (by rw [hn.1, hn.2])
  · rintro (h | h) e
    · exact h (and_inj e).1
    · exact h (and_inj e).2

/-- Occurrence of a variable in a term. -/
def OccT (v t : V) : Prop := replaceTerm v 0 t ≠ t

theorem freeIn_eqn_iff (v a b : V) : FreeIn v (eqn a b) ↔ OccT v a ∨ OccT v b := by
  unfold OccT
  rw [freeIn_iff_zero, sub_eqn]
  constructor
  · intro h; by_contra hn; push_neg at hn; exact h (by rw [hn.1, hn.2])
  · rintro (h | h) e
    · exact h (eqn_inj e).1
    · exact h (eqn_inj e).2

/-! ### Environments -/

@[simp] theorem lookupUpTo_zero (env w : V) : lookupUpTo 0 env w = 0 := by
  simp [lookupUpTo, lookupProg]

theorem lookupUpTo_succ (n env w : V) :
    lookupUpTo (n + 1) env w = if π₁ (nth env n) = w then π₂ (nth env n) else lookupUpTo n env w := by
  unfold lookupUpTo lookupProg; rw [Program.eval_rec_succ]
  simp [lookupStep, Program.k, Program.acc, Program.par]

@[simp] theorem lookupE_nil (w : V) : lookupE 0 w = 0 := by simp [lookupE]

private theorem lookupUpTo_concat (env x w : V) : ∀ n : V, n ≤ len env →
    lookupUpTo n (concat env x) w = lookupUpTo n env w := by
  intro n
  induction n using paInd
  · arith_def
  case z => intro _; simp
  case step n ih =>
    intro hn
    have l : n < len env := lt_of_lt_of_le (by simp) hn
    rw [lookupUpTo_succ, lookupUpTo_succ, concat_nth_lt _ _ l, ih (le_of_lt l)]

/-- **Extension**: `(env ∪ {(v,a)})(w) = a` if `w = v`, else `env(w)`. -/
theorem lookupE_concat (env v a w : V) :
    lookupE (concat env ⟪v, a⟫) w = if v = w then a else lookupE env w := by
  unfold lookupE
  rw [len_concat, lookupUpTo_succ, concat_nth_len, pi₁_pair, pi₂_pair,
    lookupUpTo_concat env _ w (len env) le_rfl]

@[simp] theorem len_zipEnv (xs α : V) : len (zipEnv xs α) = len xs := by simp [zipEnv]

theorem nth_zipEnv {xs α i : V} (hi : i < len xs) : nth (zipEnv xs α) i = ⟪nth xs i, nth α i⟫ := by
  unfold zipEnv
  rw [Program.tab_entry _ _ _ _ hi]
  simp [zipStep, Program.k, Program.par]

private theorem lookupUpTo_zip {xs α w : V} (hd : DistinctUpTo (len xs) xs) : ∀ n : V, n ≤ len xs →
    (∀ i < n, nth xs i = w → lookupUpTo n (zipEnv xs α) w = nth α i) ∧
    ((∀ i < n, nth xs i ≠ w) → lookupUpTo n (zipEnv xs α) w = 0) := by
  intro n
  induction n using paInd
  · arith_def
  case z => intro _; simp
  case step n ih =>
    intro hn
    have l : n < len xs := lt_of_lt_of_le (by simp) hn
    obtain ⟨ih1, ih2⟩ := ih (le_of_lt l)
    rw [lookupUpTo_succ, nth_zipEnv l, pi₁_pair, pi₂_pair]
    refine ⟨fun i hi e => ?_, fun h => ?_⟩
    · by_cases en : nth xs n = w
      · rw [if_pos en, hd n l i (lt_of_lt_of_le hi hn) (en.trans e.symm)]
      · rw [if_neg en]
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with l' | rfl
        · exact ih1 i l' e
        · exact absurd e en
    · rw [if_neg (h n (by simp))]
      exact ih2 (fun i hi => h i (lt_trans hi (by simp)))

/-- The canonical assignment: `zipEnv xs α` maps `xs_i` to `α_i` (distinct `xs`). -/
theorem lookup_zip {xs α : V} (hd : DistinctUpTo (len xs) xs) {i : V} (hi : i < len xs) :
    lookupE (zipEnv xs α) (nth xs i) = nth α i := by
  unfold lookupE; rw [len_zipEnv]
  exact (lookupUpTo_zip hd (len xs) le_rfl).1 i hi rfl

theorem lookup_zip_fresh {xs α w : V} (hd : DistinctUpTo (len xs) xs) (h : ∀ i < len xs, nth xs i ≠ w) :
    lookupE (zipEnv xs α) w = 0 := by
  unfold lookupE; rw [len_zipEnv]
  exact (lookupUpTo_zip hd (len xs) le_rfl).2 h

@[simp] theorem len_restr (env ys : V) : len (restr env ys) = len ys := by simp [restr]

theorem nth_restr {env ys j : V} (hj : j < len ys) : nth (restr env ys) j = lookupE env (nth ys j) := by
  unfold restr
  rw [Program.tab_entry _ _ _ _ hj]
  simp [restrStep, Program.k, Program.par, eval_lookupP]

@[simp] theorem len_numList (α : V) : len (numList α) = len α := by simp [numList]

theorem nth_numList {α i : V} (hi : i < len α) : nth (numList α) i = num (nth α i) := by
  unfold numList
  rw [Program.tab_entry _ _ _ _ hi]
  simp [numStep, Program.k, Program.par]

theorem numList_closed (α : V) : ClosedUpTo (len α) (numList α) := by
  intro i hi; rw [nth_numList hi]; exact num_closed _

/-! ### Term values under an environment -/

private theorem unfoldTval (env t : V) :
    tvalE env t = tvalStep.eval ⟪t, ⟪Program.tab tvalStep t env, env⟫⟫ := by
  simp [tvalE, tvalProg, Program.eval_below]

private theorem prevTval (env t a : V) (h : a < t) : nth (Program.tab tvalStep t env) a = tvalE env a := by
  rw [Program.tab_entry _ _ _ _ h, unfoldTval]

private theorem tvalStep_eval (env t hist : V) :
    tvalStep.eval ⟪t, ⟪hist, env⟫⟫ =
      if t = 0 then 0 else if (t - 1) % 4 = 0 then lookupE env ((t - 1) / 4)
      else if (t - 1) % 4 = 1 then nth hist ((t - 1) / 4) + 1
      else if (t - 1) % 4 = 2 then nth hist (π₁ ((t - 1) / 4)) + nth hist (π₂ ((t - 1) / 4))
      else nth hist (π₁ ((t - 1) / 4)) * nth hist (π₂ ((t - 1) / 4)) := by
  simp [tvalStep, Program.k, Program.acc, Program.par, eval_lookupP]

@[simp] theorem tvalE_zero (env : V) : tvalE env 0 = 0 := by rw [unfoldTval, tvalStep_eval]; simp

@[simp] theorem tvalE_var (env v : V) : tvalE env (variableTerm v) = lookupE env v := by
  have d : (variableTerm v - 1) / 4 = v := by rw [var_pred]; simp
  have m : (variableTerm v - 1) % 4 = 0 := by rw [var_pred]; simp
  rw [unfoldTval, tvalStep_eval, if_neg (var_pos v), m, if_pos rfl, d]

@[simp] theorem tvalE_succ (env t : V) : tvalE env (succ t) = tvalE env t + 1 := by
  have d : (succ t - 1) / 4 = t := by rw [succ_pred]; simpa using tag_div t 1 (by decide)
  have m : (succ t - 1) % 4 = 1 := by rw [succ_pred]; simp
  rw [unfoldTval, tvalStep_eval, if_neg (succ_pos t), m, if_neg n10, if_pos rfl, d,
    prevTval _ _ _ (lt_succT t)]

@[simp] theorem tvalE_add (env t u : V) : tvalE env (Code.add t u) = tvalE env t + tvalE env u := by
  have d : (Code.add t u - 1) / 4 = ⟪t, u⟫ := by rw [add_pred]; simpa using tag_div ⟪t, u⟫ 2 (by decide)
  have m : (Code.add t u - 1) % 4 = 2 := by rw [add_pred]; simpa using tag_mod ⟪t, u⟫ 2 (by decide)
  rw [unfoldTval, tvalStep_eval, if_neg (add_pos t u), m, if_neg n20, if_neg n21, if_pos rfl, d,
    pi₁_pair, pi₂_pair, prevTval _ _ _ (lt_addL t u), prevTval _ _ _ (lt_addR t u)]

@[simp] theorem tvalE_mul (env t u : V) : tvalE env (Code.mul t u) = tvalE env t * tvalE env u := by
  have d : (Code.mul t u - 1) / 4 = ⟪t, u⟫ := by rw [mul_pred]; simpa using tag_div ⟪t, u⟫ 3 (by decide)
  have m : (Code.mul t u - 1) % 4 = 3 := by rw [mul_pred]; simpa using tag_mod ⟪t, u⟫ 3 (by decide)
  rw [unfoldTval, tvalStep_eval, if_neg (mul_pos t u), m, if_neg n30, if_neg n31, if_neg n32, d,
    pi₁_pair, pi₂_pair, prevTval _ _ _ (lt_mulL t u), prevTval _ _ _ (lt_mulR t u)]

/-- The value of a term depends only on the environment at its variables. -/
theorem tvalE_congr (env env' : V) : ∀ t : V, (∀ w, OccT w t → lookupE env w = lookupE env' w) →
    tvalE env t = tvalE env' t := by
  apply paStrong
  · unfold OccT; arith_def
  intro t ih h
  rcases termCases t with rfl | ⟨y, rfl⟩ | ⟨u, rfl⟩ | ⟨u, w, rfl⟩ | ⟨u, w, rfl⟩
  · simp
  · rw [tvalE_var, tvalE_var]
    refine h y ?_
    unfold OccT; rw [sub_variableTerm, if_pos rfl]; exact (variableTerm_ne_zero y).symm
  · have : ∀ v, OccT v u → OccT v (succ u) := fun v hv e => hv (succ_inj (by rw [← sub_succ]; exact e))
    rw [tvalE_succ, tvalE_succ, ih u (lt_succT u) (fun v hv => h v (this v hv))]
  · have h1 : ∀ v, OccT v u → OccT v (Code.add u w) := fun v hv e => hv (add_inj (by rw [← Code.sub_add]; exact e)).1
    have h2 : ∀ v, OccT v w → OccT v (Code.add u w) := fun v hv e => hv (add_inj (by rw [← Code.sub_add]; exact e)).2
    rw [tvalE_add, tvalE_add, ih u (lt_addL u w) (fun v hv => h v (h1 v hv)),
      ih w (lt_addR u w) (fun v hv => h v (h2 v hv))]
  · have h1 : ∀ v, OccT v u → OccT v (Code.mul u w) := fun v hv e => hv (mul_inj (by rw [← Code.sub_mul]; exact e)).1
    have h2 : ∀ v, OccT v w → OccT v (Code.mul u w) := fun v hv e => hv (mul_inj (by rw [← Code.sub_mul]; exact e)).2
    rw [tvalE_mul, tvalE_mul, ih u (lt_mulL u w) (fun v hv => h v (h1 v hv)),
      ih w (lt_mulR u w) (fun v hv => h v (h2 v hv))]

/-! ### Closing a term preserves its assigned value -/

/-- **Closing preserves values**: `value(t[ᾱ/x⃗]) = tvalE (zipEnv x⃗ α) t`, distinct `x⃗`. -/
theorem value_simulTerm {xs α : V} (hd : DistinctUpTo (len xs) xs) (hl : len α = len xs) :
    ∀ t : V, value (simulTermUpTo (len xs) xs (numList α) t) = tvalE (zipEnv xs α) t := by
  have hc : ClosedUpTo (len xs) (numList α) := by rw [← hl]; exact numList_closed α
  apply paStrong
  · unfold simulTermUpTo; arith_def
  intro t ih
  rcases termCases t with rfl | ⟨y, rfl⟩ | ⟨u, rfl⟩ | ⟨u, w, rfl⟩ | ⟨u, w, rfl⟩
  · rw [simulTerm_closed _ _ closed_zero', val_zero, tvalE_zero]
  · rw [tvalE_var]
    by_cases hm : ∃ i < len xs, nth xs i = y
    · obtain ⟨i, hi, rfl⟩ := hm
      rw [simulTerm_var_hit xs _ (len xs) hd hc i hi, nth_numList (hl ▸ hi), val_num, lookup_zip hd hi]
    · push_neg at hm
      rw [simulTerm_var_fresh xs _ y _ hm, val_variableTerm, lookup_zip_fresh hd hm]
  · rw [simulTerm_succ, val_succ, tvalE_succ, ih u (lt_succT u)]
  · rw [simulTerm_add, val_add, tvalE_add, ih u (lt_addL u w), ih w (lt_addR u w)]
  · rw [simulTerm_mul, val_mul, tvalE_mul, ih u (lt_mulL u w), ih w (lt_mulR u w)]

/-! ### Literal identity of two simultaneous substitutions -/

/-- At the variable `v`, both substitutions leave it alone, or both replace it by the same
term. -/
def SameAt (v n xs ts m ys ss : V) : Prop :=
  ((∀ i < n, nth xs i ≠ v) ∧ (∀ j < m, nth ys j ≠ v)) ∨
    (∃ i < n, ∃ j < m, nth xs i = v ∧ nth ys j = v ∧ nth ts i = nth ss j)

private theorem occ_succ {v u : V} (h : OccT v u) : OccT v (succ u) :=
  fun e => h (succ_inj (by rw [← sub_succ]; exact e))
private theorem occ_addL {v u w : V} (h : OccT v u) : OccT v (Code.add u w) :=
  fun e => h (add_inj (by rw [← Code.sub_add]; exact e)).1
private theorem occ_addR {v u w : V} (h : OccT v w) : OccT v (Code.add u w) :=
  fun e => h (add_inj (by rw [← Code.sub_add]; exact e)).2
private theorem occ_mulL {v u w : V} (h : OccT v u) : OccT v (Code.mul u w) :=
  fun e => h (mul_inj (by rw [← Code.sub_mul]; exact e)).1
private theorem occ_mulR {v u w : V} (h : OccT v w) : OccT v (Code.mul u w) :=
  fun e => h (mul_inj (by rw [← Code.sub_mul]; exact e)).2
private theorem occ_var (y : V) : OccT y (variableTerm y) := by
  unfold OccT; rw [sub_variableTerm, if_pos rfl]; exact (variableTerm_ne_zero y).symm

/-- Terms: the substitutions agree when they agree at each variable of the term. -/
theorem simulTerm_ext (n xs ts m ys ss : V) :
    ∀ a : V, (∀ v, OccT v a →
      simulTermUpTo n xs ts (variableTerm v) = simulTermUpTo m ys ss (variableTerm v)) →
      simulTermUpTo n xs ts a = simulTermUpTo m ys ss a := by
  apply paStrong
  · unfold OccT simulTermUpTo; arith_def
  intro a ih h
  rcases termCases a with rfl | ⟨y, rfl⟩ | ⟨u, rfl⟩ | ⟨u, w, rfl⟩ | ⟨u, w, rfl⟩
  · rw [simulTerm_closed _ _ closed_zero', simulTerm_closed _ _ closed_zero']
  · exact h y (occ_var y)
  · rw [simulTerm_succ, simulTerm_succ, ih u (lt_succT u) (fun v hv => h v (occ_succ hv))]
  · rw [simulTerm_add, simulTerm_add, ih u (lt_addL u w) (fun v hv => h v (occ_addL hv)),
      ih w (lt_addR u w) (fun v hv => h v (occ_addR hv))]
  · rw [simulTerm_mul, simulTerm_mul, ih u (lt_mulL u w) (fun v hv => h v (occ_mulL hv)),
      ih w (lt_mulR u w) (fun v hv => h v (occ_mulR hv))]

/-- A variable under a substitution of closed terms for distinct variables: replaced by
`ts_i` at a hit `xs_i = v`, unchanged if `v` is not listed. -/
theorem simulTerm_var_eq {n xs ts v : V} (hd : DistinctUpTo n xs) (hc : ClosedUpTo n ts) :
    (∀ i < n, nth xs i = v → simulTermUpTo n xs ts (variableTerm v) = nth ts i) ∧
    ((∀ i < n, nth xs i ≠ v) → simulTermUpTo n xs ts (variableTerm v) = variableTerm v) :=
  ⟨fun i hi e => by rw [← e]; exact simulTerm_var_hit xs ts n hd hc i hi,
    fun h => simulTerm_var_fresh xs ts v n h⟩

/-- At a binder `y`: on the deleted lists a variable `v ≠ y` is treated as on the original
lists, and `y` itself is left alone. -/
theorem simulTerm_del_var {y n xs ts v : V} (hd : DistinctUpTo n xs) (hc : ClosedUpTo n ts) :
    simulTermUpTo (len (delX y n xs ts)) (delX y n xs ts) (delT y n xs ts) (variableTerm v) =
      if v = y then variableTerm v else simulTermUpTo n xs ts (variableTerm v) := by
  have hd' := delX_distinct (y := y) (ts := ts) hd
  have hc' := delT_closed (y := y) (xs := xs) hc
  have fresh_of : (∀ i < n, nth xs i ≠ v) →
      ∀ j < len (delX y n xs ts), nth (delX y n xs ts) j ≠ v := by
    intro f j hj e'
    obtain ⟨i, hi, -, -, h1, -⟩ := delX_spec y xs ts n j hj
    exact f i hi (h1.symm.trans e')
  by_cases e : v = y
  · rw [if_pos e]
    refine (simulTerm_var_eq hd' hc').2 (fun j hj e' => ?_)
    obtain ⟨i, -, -, hne, h1, -⟩ := delX_spec y xs ts n j hj
    exact hne (h1.symm.trans (e'.trans e))
  · rw [if_neg e]
    by_cases hm : ∃ i < n, nth xs i = v
    · obtain ⟨i, hi, ei⟩ := hm
      obtain ⟨j, hj, a1, b1⟩ := del_complete y xs ts n i hi (fun h0 => e (ei.symm.trans h0))
      rw [(simulTerm_var_eq hd' hc').1 j hj (a1.trans ei), (simulTerm_var_eq hd hc).1 i hi ei, b1]
    · push_neg at hm
      rw [(simulTerm_var_eq hd' hc').2 (fresh_of hm), (simulTerm_var_eq hd hc).2 hm]

/-- A packed substitution `A = ⟪n, ⟪xs, ts⟫⟫` (used only to keep the induction formula
below small). -/
noncomputable def sbP (A f : V) : V := simulUpTo (π₁ A) (π₁ (π₂ A)) (π₂ (π₂ A)) f
noncomputable def svP (A v : V) : V := simulTermUpTo (π₁ A) (π₁ (π₂ A)) (π₂ (π₂ A)) (variableTerm v)
def OkP (A : V) : Prop := DistinctUpTo (π₁ A) (π₁ (π₂ A)) ∧ ∀ i < π₁ A, cbit (nth (π₂ (π₂ A)) i) = 1

instance sbPDef : Language.DefinableFunction₂ ℒₒᵣ (sbP (V := V)) := by unfold sbP; arith_def
instance svPDef : Language.DefinableFunction₂ ℒₒᵣ (svP (V := V)) := by unfold svP; arith_def
instance okPDef : Language.DefinablePred ℒₒᵣ (OkP (V := V)) := by unfold OkP DistinctUpTo; arith_def

private theorem okP_iff (n xs ts : V) : OkP ⟪n, ⟪xs, ts⟫⟫ ↔ DistinctUpTo n xs ∧ ClosedUpTo n ts := by
  unfold OkP ClosedUpTo; simp only [pi₁_pair, pi₂_pair, closed_iff_cbit]

private theorem simul_ext_packed : ∀ f A B : V, OkP A → OkP B →
    (∀ v, replace v 0 f ≠ f → svP A v = svP B v) → sbP A f = sbP B f := by
  apply paStrong
  · arith_def
  intro f ih A B hA hB h
  obtain ⟨n, xs, ts, rfl⟩ : ∃ n xs ts, A = ⟪n, ⟪xs, ts⟫⟫ := ⟨π₁ A, π₁ (π₂ A), π₂ (π₂ A), by simp⟩
  obtain ⟨m, ys, ss, rfl⟩ : ∃ m ys ss, B = ⟪m, ⟪ys, ss⟫⟫ := ⟨π₁ B, π₁ (π₂ B), π₂ (π₂ B), by simp⟩
  obtain ⟨hd, hc⟩ := (okP_iff n xs ts).mp hA
  obtain ⟨hd', hc'⟩ := (okP_iff m ys ss).mp hB
  unfold sbP svP at *
  simp only [pi₁_pair, pi₂_pair] at h ⊢
  have h' : ∀ v, FreeIn v f →
      simulTermUpTo n xs ts (variableTerm v) = simulTermUpTo m ys ss (variableTerm v) :=
    fun v hv => h v ((freeIn_iff_zero v f).mp hv)
  have ih' : ∀ p < f, ∀ n xs ts m ys ss : V, DistinctUpTo n xs → ClosedUpTo n ts →
      DistinctUpTo m ys → ClosedUpTo m ss → (∀ v, FreeIn v p →
        simulTermUpTo n xs ts (variableTerm v) = simulTermUpTo m ys ss (variableTerm v)) →
      simulUpTo n xs ts p = simulUpTo m ys ss p := by
    intro p hp n xs ts m ys ss hd hc hd' hc' hv
    have := ih p hp ⟪n, ⟪xs, ts⟫⟫ ⟪m, ⟪ys, ss⟫⟫ ((okP_iff n xs ts).mpr ⟨hd, hc⟩)
      ((okP_iff m ys ss).mpr ⟨hd', hc'⟩) (by
        intro v hv'; simp only [pi₁_pair, pi₂_pair]
        exact hv v ((freeIn_iff_zero v p).mpr hv'))
    simpa only [pi₁_pair, pi₂_pair] using this
  rcases formulaCases f with ⟨a, b, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨y, p, rfl⟩
  · rw [simul_eqn, simul_eqn,
      simulTerm_ext n xs ts m ys ss a (fun v hv => h' v ((freeIn_eqn_iff v a b).mpr (Or.inl hv))),
      simulTerm_ext n xs ts m ys ss b (fun v hv => h' v ((freeIn_eqn_iff v a b).mpr (Or.inr hv)))]
  · rw [simul_neg, simul_neg, ih' p (lt_negF p) n xs ts m ys ss hd hc hd' hc'
      (fun v hv => h' v ((freeIn_neg_iff v p).mpr hv))]
  · rw [simul_and, simul_and,
      ih' p (lt_andL p q) n xs ts m ys ss hd hc hd' hc'
        (fun v hv => h' v ((freeIn_and_iff v p q).mpr (Or.inl hv))),
      ih' q (lt_andR p q) n xs ts m ys ss hd hc hd' hc'
        (fun v hv => h' v ((freeIn_and_iff v p q).mpr (Or.inr hv)))]
  · rw [simul_allQ_del, simul_allQ_del]
    unfold simul
    congr 1
    refine ih' p (lt_allQF y p) _ _ _ _ _ _ (delX_distinct hd) (delT_closed hc)
      (delX_distinct hd') (delT_closed hc') ?_
    intro v hv
    rw [simulTerm_del_var hd hc, simulTerm_del_var hd' hc']
    by_cases e : v = y
    · rw [if_pos e, if_pos e]
    · rw [if_neg e, if_neg e]
      exact h' v ((freeIn_allQ_iff v y p).mpr ⟨e, hv⟩)

/-- **Literal identity.** Two simultaneous substitutions of closed terms for distinct
variables give the same code when they agree (`SameAt`) at every free variable.
Induction on the formula; at a binder the bound variable is deleted from both lists. -/
theorem simul_ext (f : V) : ∀ n xs ts m ys ss : V, DistinctUpTo n xs → DistinctUpTo m ys →
    ClosedUpTo n ts → ClosedUpTo m ss → (∀ v, FreeIn v f → SameAt v n xs ts m ys ss) →
    simulUpTo n xs ts f = simulUpTo m ys ss f := by
  intro n xs ts m ys ss hd hd' hc hc' h
  have := simul_ext_packed f ⟪n, ⟪xs, ts⟫⟫ ⟪m, ⟪ys, ss⟫⟫ ((okP_iff n xs ts).mpr ⟨hd, hc⟩)
    ((okP_iff m ys ss).mpr ⟨hd', hc'⟩) (fun v hv => ?_)
  · unfold sbP at this; simpa only [pi₁_pair, pi₂_pair] using this
  unfold svP; simp only [pi₁_pair, pi₂_pair]
  rcases h v ((freeIn_iff_zero v f).mpr hv) with ⟨f1, f2⟩ | ⟨i, hi, j, hj, e1, e2, e3⟩
  · rw [(simulTerm_var_eq hd hc).2 f1, (simulTerm_var_eq hd' hc').2 f2]
  · rw [(simulTerm_var_eq hd hc).1 i hi e1, (simulTerm_var_eq hd' hc').1 j hj e2, e3]

/-! ### Legal pairs and the closing identities -/

/-- `α` is an assignment to `φ` with domain exactly `FV(φ)` (canonical coding). -/
def Legal (f α : V) : Prop := len α = len (fvl f)

instance legalDef : Language.DefinableRel ℒₒᵣ (Legal (V := V)) := by unfold Legal; arith_def

theorem legal_restr (env f : V) : Legal f (restr env (fvl f)) := by simp [Legal]

theorem legal_neg_iff (p α : V) : Legal (Code.neg p) α ↔ Legal p α := by simp [Legal]

/-- Closing gives a sentence. -/
theorem sent_close {f α : V} (h : Legal f α) : Sent (close f α) := by
  unfold close
  rw [sent_simul_iff (by rw [← h]; exact numList_closed α)]
  intro v hv; exact (fvl_mem f v).mpr hv

/-- Restricting a canonical assignment to the free variables of a formula they cover. -/
theorem simul_restr {xs α f : V} (hd : DistinctUpTo (len xs) xs) (hl : len α = len xs)
    (hcov : ∀ v, FreeIn v f → ∃ i < len xs, nth xs i = v) :
    simul xs (numList α) f = close f (restr (zipEnv xs α) (fvl f)) := by
  unfold close simul
  refine simul_ext f _ _ _ _ _ _ hd (fvl_distinct f) (by rw [← hl]; exact numList_closed α)
    (by rw [← len_restr (zipEnv xs α) (fvl f)]; exact numList_closed _) ?_
  intro v hv
  obtain ⟨i, hi, e1⟩ := hcov v hv
  obtain ⟨j, hj, e2⟩ := (fvl_mem f v).mpr hv
  right
  refine ⟨i, hi, j, hj, e1, e2, ?_⟩
  rw [nth_numList (hl ▸ hi), nth_numList (by rw [len_restr]; exact hj), nth_restr hj, e2, ← e1,
    lookup_zip hd hi]

theorem close_neg (p α : V) : close (Code.neg p) α = Code.neg (close p α) := by
  unfold close simul; rw [fvl_neg, simul_neg]

/-- At a conjunction, closing commutes with the restricted assignments. -/
theorem close_and {p q α : V} (h : Legal (Code.and p q) α) :
    close (Code.and p q) α =
      Code.and (close p (restr (zipEnv (fvl (Code.and p q)) α) (fvl p)))
        (close q (restr (zipEnv (fvl (Code.and p q)) α) (fvl q))) := by
  have e : close (Code.and p q) α = Code.and (simul (fvl (Code.and p q)) (numList α) p)
      (simul (fvl (Code.and p q)) (numList α) q) := by
    unfold close simul; rw [simul_and]
  rw [e, simul_restr (fvl_distinct _) h, simul_restr (fvl_distinct _) h]
  · intro v hv; exact (fvl_mem _ v).mpr ((freeIn_and_iff v p q).mpr (Or.inr hv))
  · intro v hv; exact (fvl_mem _ v).mpr ((freeIn_and_iff v p q).mpr (Or.inl hv))

/-- A legal assignment to `Qv θ` does not mention `v`, so closing passes the binder. -/
theorem close_allQ_eq (v θ α : V) : close (allQ v θ) α = allQ v (simul (fvl (allQ v θ)) (numList α) θ) := by
  unfold close simul
  refine simul_allQ_fresh _ _ _ _ _ (fun i hi e => ?_)
  have := fvl_free hi
  rw [e, freeIn_allQ_iff] at this
  exact this.1 rfl

theorem nth_concat_cases {xs x i : V} (hi : i < len (concat xs x)) :
    (i < len xs ∧ nth (concat xs x) i = nth xs i) ∨ (i = len xs ∧ nth (concat xs x) i = x) := by
  rw [len_concat] at hi
  rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with l | rfl
  · exact Or.inl ⟨l, concat_nth_lt _ _ l⟩
  · exact Or.inr ⟨rfl, concat_nth_len _ _⟩

theorem numList_concat (α a : V) : numList (concat α a) = concat (numList α) (num a) := by
  refine nth_ext (by simp) (fun i hi => ?_)
  rw [len_numList] at hi
  rw [nth_numList hi]
  rcases nth_concat_cases hi with ⟨l, e⟩ | ⟨rfl, e⟩
  · rw [e, concat_nth_lt _ _ (by rw [len_numList]; exact l), nth_numList l]
  · rw [e, concat_nth_len' _ _ (len_numList α)]

theorem zipEnv_concat {xs α : V} (hl : len α = len xs) (v a : V) :
    zipEnv (concat xs v) (concat α a) = concat (zipEnv xs α) ⟪v, a⟫ := by
  refine nth_ext (by simp) (fun i hi => ?_)
  rw [len_zipEnv] at hi
  rw [nth_zipEnv hi]
  rcases nth_concat_cases hi with ⟨l, e⟩ | ⟨rfl, e⟩
  · rw [e, concat_nth_lt _ _ (hl ▸ l), concat_nth_lt _ _ (by rw [len_zipEnv]; exact l), nth_zipEnv l]
  · rw [e, concat_nth_len' _ _ hl, concat_nth_len' _ _ (len_zipEnv xs α)]

/-- **The quantifier identity** (paper 3, proof of Theorem `sat`): for a legal assignment
`α` to `∀v θ`, closing the other free variables of `θ` and then substituting `ā` for `v`
gives exactly `close θ ((α ∪ {(v,a)}) ↾ FV(θ))`. Vacuous binders included. -/
theorem close_allQ_inst {v θ α : V} (h : Legal (allQ v θ) α) (a : V) :
    replace v (num a) (simul (fvl (allQ v θ)) (numList α) θ) =
      close θ (restr (concat (zipEnv (fvl (allQ v θ)) α) ⟪v, a⟫) (fvl θ)) := by
  set xs := fvl (allQ v θ) with hxs
  have hfresh : ∀ i < len xs, nth xs i ≠ v := by
    intro i hi e
    have := fvl_free hi
    rw [← hxs, e, freeIn_allQ_iff] at this
    exact this.1 rfl
  have hd : DistinctUpTo (len (concat xs v)) (concat xs v) := by
    intro i hi j hj e
    rcases nth_concat_cases hi with ⟨li, ei⟩ | ⟨rfl, ei⟩ <;>
    rcases nth_concat_cases hj with ⟨lj, ej⟩ | ⟨rfl, ej⟩
    · rw [ei, ej] at e; exact fvl_distinct _ i li j lj e
    · rw [ei, ej] at e; exact absurd e (hfresh i li)
    · rw [ei, ej] at e; exact absurd e.symm (hfresh j lj)
    · rfl
  have h0 : len α = len xs := h
  have hl' : len (concat α a) = len (concat xs v) := by rw [len_concat, len_concat, h0]
  have e1 : replace v (num a) (simul xs (numList α) θ) = simul (concat xs v) (numList (concat α a)) θ := by
    unfold simul
    rw [numList_concat, len_concat, Tree.simulUpTo_concat rfl (by rw [len_numList]; exact h0)]
  rw [e1, simul_restr hd hl', zipEnv_concat h]
  intro w hw
  by_cases e : w = v
  · exact ⟨len xs, by rw [len_concat]; exact lt_add_one _, by rw [concat_nth_len, e]⟩
  · obtain ⟨i, hi, ei⟩ := (fvl_mem _ w).mpr ((freeIn_allQ_iff w v θ).mpr ⟨e, hw⟩)
    exact ⟨i, by rw [len_concat]; exact lt_trans hi (lt_add_one _), by rw [concat_nth_lt _ _ hi]; exact ei⟩

/-- At an equation: the closed instance is an equation of closed terms whose values are the
values of the two sides under the assignment. -/
theorem close_eqn {a b α : V} (h : Legal (eqn a b) α) :
    ∃ a' b', close (eqn a b) α = eqn a' b' ∧ Code.ClosedTerm a' ∧ Code.ClosedTerm b' ∧
      value a' = tvalE (zipEnv (fvl (eqn a b)) α) a ∧ value b' = tvalE (zipEnv (fvl (eqn a b)) α) b := by
  have hs := sent_close h
  have e : close (eqn a b) α =
      eqn (simulTermUpTo (len (fvl (eqn a b))) (fvl (eqn a b)) (numList α) a)
        (simulTermUpTo (len (fvl (eqn a b))) (fvl (eqn a b)) (numList α) b) := by
    unfold close simul; rw [simul_eqn]
  rw [e] at hs
  refine ⟨_, _, e, fun x r => ?_, fun x r => ?_, value_simulTerm (fvl_distinct _) h a,
    value_simulTerm (fvl_distinct _) h b⟩
  · have := hs x r; rw [sub_eqn] at this; exact (eqn_inj this).1
  · have := hs x r; rw [sub_eqn] at this; exact (eqn_inj this).2

end PropSnd.Witness
