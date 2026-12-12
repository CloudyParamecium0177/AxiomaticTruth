import PropSnd.Hilbert.SimulSubst

/-!
# Round 4: logical trees (shared by paper 2 §5.2 and paper 3)

This file is new in round 4. It is the first node of the common plan for
Proposition 5.2 (`witness-classes`) of the propositional soundness paper and
Theorem 1 (`transfer`) of *Compositional Truth with Closed-Term Witnesses*.
Everything is stated in an arbitrary model of PA, for all
internal codes.

**Logical tree.** `sk f` keeps the kind and order of the logical symbols of the
formula code `f`, drops the variable name at each quantifier and replaces each
equation by the leaf `0` (paper 3: `sk(θ)`; paper 2: `k(e)`). In the object language
of this project the primitive logical symbols are `=`, `¬`, `∧`, `∀`; `∨`, `→`, `∃`
are the fixed abbreviations of `Code`, so a tree has only `¬`, `∧`, `∀` nodes. Tree
codes use the same tags as formula codes: `tNeg κ = 4κ+1`, `tAnd κ η = 4⟪κ,η⟫+2`,
`tAll κ = 4κ+3`, leaf `0`. `sk` is one course-of-values recursion on codes
(`Program.byCode`).

**Results.**
* `sk_eqn`, `sk_neg`, `sk_and`, `sk_allQ`: the defining clauses.
* `sk_replace`: `sk(θ[t/v]) = sk(θ)` for every code `t` (display (sk) of paper 3; the
  invariance in the proof of Proposition 5.2). Closedness of `t` is not needed: the
  project's substitution changes only term positions and never renames binders.
* `sk_simulUpTo`, `sk_simul`: the same for the internal simultaneous substitution of
  any internal length.
* `simulUpTo_congr`, `simulUpTo_concat`: the simultaneous substitution depends only on
  the first `n` entries of its lists, and extending both lists by one entry is one
  more single substitution. These are the list identities needed for fixed-formula
  disquotation (next node of the plan).
-/

namespace PropSnd.Hilbert.Tree
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open Code Simul

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-! ### Tree constructors and the tree function -/

/-- Tree of a negation. -/
def tNeg (κ : V) : V := κ * 4 + 1
/-- Tree of a conjunction. -/
noncomputable def tAnd (κ η : V) : V := ⟪κ, η⟫ * 4 + 2
/-- Tree of a universal quantification (the variable name is dropped). -/
def tAll (κ : V) : V := κ * 4 + 3

section programs
open Program

def skStep : Program :=
  let d := quot k (constant 4)
  let m := modulo k (constant 4)
  condEq m one (plus (times (entry acc d) (constant 4)) one)
    (condEq m (constant 2)
      (plus (times (pair (entry acc (fst d)) (entry acc (snd d))) (constant 4)) (constant 2))
      (condEq m (constant 3) (plus (times (entry acc (snd d)) (constant 4)) (constant 3)) zero))

def skProg : Program := byCode skStep arg zero

end programs

/-- The logical tree of a formula code. -/
noncomputable def sk (f : V) : V := skProg.eval f

instance skDef : Language.DefinableFunction₁ ℒₒᵣ (sk (V := V)) := by unfold sk; arith_def

private theorem unfoldSk (f : V) :
    sk f = skStep.eval ⟪f, ⟪Program.tab skStep f 0, 0⟫⟫ := by
  simp [sk, skProg, Program.eval_below]

private theorem prevSk (f a : V) (h : a < f) : nth (Program.tab skStep f 0) a = sk a := by
  rw [Program.tab_entry _ _ _ _ h, unfoldSk]

private theorem skStep_eval (f hist : V) :
    skStep.eval ⟪f, ⟪hist, 0⟫⟫ =
      if f % 4 = 1 then nth hist (f / 4) * 4 + 1
      else if f % 4 = 2 then ⟪nth hist (π₁ (f / 4)), nth hist (π₂ (f / 4))⟫ * 4 + 2
      else if f % 4 = 3 then nth hist (π₂ (f / 4)) * 4 + 3 else 0 := by
  by_cases h1 : f % 4 = 1
  · simp [skStep, Program.k, Program.acc, h1]
  · by_cases h2 : f % 4 = 2
    · simp [skStep, Program.k, Program.acc, h2]
    · by_cases h3 : f % 4 = 3
      · simp [skStep, Program.k, Program.acc, h3]
      · simp [skStep, Program.k, Program.acc, h1, h2, h3]

@[simp] theorem sk_eqn (t u : V) : sk (eqn t u) = 0 := by
  have m : (eqn t u) % 4 = 0 := by simp [eqn]
  rw [unfoldSk, skStep_eval]; simp [m]

@[simp] theorem sk_neg (p : V) : sk (Code.neg p) = tNeg (sk p) := by
  have d : (Code.neg p) / 4 = p := by simpa [Code.neg] using Code.tag_div p 1 (by decide)
  have m : (Code.neg p) % 4 = 1 := by simp [Code.neg]
  have l : p < Code.neg p := by simpa [Code.neg] using Code.tag_lt p 1 (by decide)
  rw [unfoldSk, skStep_eval]; simp [m, d, prevSk _ _ l, tNeg]

@[simp] theorem sk_and (p q : V) : sk (Code.and p q) = tAnd (sk p) (sk q) := by
  have d : (Code.and p q) / 4 = ⟪p, q⟫ := by simpa [Code.and] using Code.tag_div ⟪p, q⟫ 2 (by decide)
  have m : (Code.and p q) % 4 = 2 := by simpa [Code.and] using Code.tag_mod ⟪p, q⟫ 2 (by decide)
  have l := Code.tag_lt ⟪p, q⟫ 2 (by decide)
  have lp : p < Code.and p q := (le_pair_left _ _).trans_lt l
  have lq : q < Code.and p q := (le_pair_right _ _).trans_lt l
  rw [unfoldSk, skStep_eval]; simp [m, d, prevSk _ _ lp, prevSk _ _ lq, tAnd]

@[simp] theorem sk_allQ (v p : V) : sk (allQ v p) = tAll (sk p) := by
  have d : (allQ v p) / 4 = ⟪v, p⟫ := by simpa [allQ] using Code.tag_div ⟪v, p⟫ 3 (by decide)
  have m : (allQ v p) % 4 = 3 := by simpa [allQ] using Code.tag_mod ⟪v, p⟫ 3 (by decide)
  have l : p < allQ v p := (le_pair_right _ _).trans_lt (by simpa [allQ] using Code.tag_lt ⟪v, p⟫ 3 (by decide))
  rw [unfoldSk, skStep_eval]; simp [m, d, prevSk _ _ l, tAll]

/-! ### Invariance under substitution -/

private theorem lt_negF (p : V) : p < Code.neg p := by simpa [Code.neg] using Code.tag_lt p 1 (by decide)
private theorem lt_andL (p q : V) : p < Code.and p q :=
  (le_pair_left _ _).trans_lt (by simpa [Code.and] using Code.tag_lt ⟪p, q⟫ 2 (by decide))
private theorem lt_andR (p q : V) : q < Code.and p q :=
  (le_pair_right _ _).trans_lt (by simpa [Code.and] using Code.tag_lt ⟪p, q⟫ 2 (by decide))
private theorem lt_allQF (y p : V) : p < Code.allQ y p :=
  (le_pair_right _ _).trans_lt (by simpa [Code.allQ] using Code.tag_lt ⟪y, p⟫ 3 (by decide))

/-- `sk(θ[t/v]) = sk(θ)`. -/
theorem sk_replace (v t : V) : ∀ f : V, sk (replace v t f) = sk f := by
  apply paStrong
  · unfold sk; arith_def
  intro f ih
  rcases formulaCases f with ⟨a, b, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨y, p, rfl⟩
  · simp
  · simp [ih p (lt_negF p)]
  · simp [ih p (lt_andL p q), ih q (lt_andR p q)]
  · by_cases e : y = v
    · simp [sub_allQ, e]
    · simp [sub_allQ, e, ih p (lt_allQF y p)]

/-- The tree is invariant under the internal simultaneous substitution. -/
theorem sk_simulUpTo (xs ts f : V) : ∀ n : V, sk (simulUpTo n xs ts f) = sk f := by
  intro n
  induction n using paInd
  · unfold sk; arith_def
  case z => simp
  case step n ih => rw [simulUpTo_succ, sk_replace, ih]

theorem sk_simul (xs ts f : V) : sk (simul xs ts f) = sk f := sk_simulUpTo xs ts f _

/-! ### List identities for the simultaneous substitution -/

/-- `simulUpTo n` depends only on the first `n` entries of its lists. -/
theorem simulUpTo_congr {xs xs' ts ts' : V} (f : V) : ∀ n : V,
    (∀ i < n, nth xs i = nth xs' i ∧ nth ts i = nth ts' i) →
      simulUpTo n xs ts f = simulUpTo n xs' ts' f := by
  intro n
  induction n using paInd
  · unfold simulUpTo; arith_def
  case z => simp
  case step n ih =>
    intro h
    obtain ⟨e1, e2⟩ := h n (by simp)
    rw [simulUpTo_succ, simulUpTo_succ, e1, e2, ih fun i hi => h i (lt_trans hi (by simp))]

/-- Extending both lists by one entry is one more single substitution. -/
theorem simulUpTo_concat {xs ts : V} (hx : len xs = n) (ht : len ts = n) (y w f : V) :
    simulUpTo (n + 1) (concat xs y) (concat ts w) f = replace y w (simulUpTo n xs ts f) := by
  rw [simulUpTo_succ, concat_nth_len' _ _ hx, concat_nth_len' _ _ ht,
    simulUpTo_congr f n fun i hi => ⟨concat_nth_lt _ _ (hx ▸ hi), concat_nth_lt _ _ (ht ▸ hi)⟩]

end PropSnd.Hilbert.Tree
