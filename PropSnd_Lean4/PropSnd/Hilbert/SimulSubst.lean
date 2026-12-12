import PropSnd.Hilbert.ClosedSubst
import PropSnd.Hilbert.PolySyntax

/-!
# Round 4: internal simultaneous substitution of closed terms

This file is new in round 4. Everything is stated in an arbitrary model of PA; the
variable list, the term list and the formula are internal objects of any length.

**Definition.** For an internal list `xs` of variables and an internal list `ts` of
terms, `simul xs ts f` is the result of replacing `xs₀` by `ts₀`, then `xs₁` by `ts₁`,
…, along the whole internal list (`simulUpTo n` stops after `n` entries). It is one
internal operation on internal tuples, defined by a single primitive recursion of
internal length `len xs`; nothing is iterated in the metatheory.

When the variables are pairwise distinct and the terms are closed, this is the
simultaneous substitution `f[ts/xs]`:
* on terms it is the lookup substitution (`simulTerm_var_hit`, `simulTerm_var_fresh`,
  `simulTerm_closed` and the clauses for `S`, `+`, `·`);
* it commutes with `=`, `¬`, `∧` (`simul_eqn`, `simul_neg`, `simul_and`), and with
  `∀y` when `y` is not among `xs` (`simul_allQ_fresh`); at `∀y` with `y` among `xs`,
  the single substitution for `y` leaves the quantified formula unchanged
  (`Code.sub_allQ`), so bound occurrences are never replaced.

**The code identity of §4.** `varList m` is the internal list of the variables
`0, …, m-1`, `H m = H_m(y₀,…,y_{m-1},z) = ⋀_{i<m}(y_i = z)` with `y_i = i`, `z = m`
(left-associated, the same pattern as `L`), and `idList (m+1)` lists `0, …, m`.
`simul_H` is the literal code identity
`H_m[s₀,…,s_{m-1},r / y₀,…,y_{m-1},z] = L(s⃗, r)` for every internal `m > 0`.
-/

namespace PropSnd.Hilbert.Simul
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open Code Poly

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

section programs
open Program

/-- Step: with parameter `⟪xs, ⟪ts, f⟫⟫`, replace `xs_k` by `ts_k` in the accumulator. -/
def simulStep : Program :=
  Program.replace (entry (fst par) k) (entry (fst (snd par)) k) acc
/-- Input `⟪n, ⟪xs, ⟪ts, f⟫⟫⟫`. -/
def simulProg : Program := recN (snd (snd arg)) simulStep

/-- The same on terms. -/
def simulTermStep : Program :=
  Program.replaceTerm (entry (fst par) k) (entry (fst (snd par)) k) acc
def simulTermProg : Program := recN (snd (snd arg)) simulTermStep

end programs

instance eqnDef' : Language.DefinableFunction₂ ℒₒᵣ (Code.eqn (V := V)) := by unfold Code.eqn; arith_def
instance allQDef' : Language.DefinableFunction₂ ℒₒᵣ (Code.allQ (V := V)) := by unfold Code.allQ; arith_def
instance succDef' : Language.DefinableFunction₁ ℒₒᵣ (Code.succ (V := V)) := by unfold Code.succ; arith_def
instance addDef' : Language.DefinableFunction₂ ℒₒᵣ (Code.add (V := V)) := by unfold Code.add; arith_def
instance mulDef' : Language.DefinableFunction₂ ℒₒᵣ (Code.mul (V := V)) := by unfold Code.mul; arith_def
instance varDef' : Language.DefinableFunction₁ ℒₒᵣ (Code.variableTerm (V := V)) := by
  unfold Code.variableTerm; arith_def

noncomputable def simulUpTo (n xs ts f : V) : V := simulProg.eval ⟪n, ⟪xs, ⟪ts, f⟫⟫⟫
noncomputable def simulTermUpTo (n xs ts u : V) : V := simulTermProg.eval ⟪n, ⟪xs, ⟪ts, u⟫⟫⟫

/-- Simultaneous substitution of the internal list `ts` for the internal list `xs`. -/
noncomputable def simul (xs ts f : V) : V := simulUpTo (len xs) xs ts f
noncomputable def simulTerm (xs ts u : V) : V := simulTermUpTo (len xs) xs ts u

@[simp] theorem simulUpTo_zero (xs ts f : V) : simulUpTo 0 xs ts f = f := by
  simp [simulUpTo, simulProg]
theorem simulUpTo_succ (n xs ts f : V) :
    simulUpTo (n+1) xs ts f = replace (nth xs n) (nth ts n) (simulUpTo n xs ts f) := by
  unfold simulUpTo simulProg; rw [Program.eval_rec_succ]
  simp [simulStep, Program.k, Program.acc, Program.par]

@[simp] theorem simulTermUpTo_zero (xs ts u : V) : simulTermUpTo 0 xs ts u = u := by
  simp [simulTermUpTo, simulTermProg]
theorem simulTermUpTo_succ (n xs ts u : V) :
    simulTermUpTo (n+1) xs ts u = replaceTerm (nth xs n) (nth ts n) (simulTermUpTo n xs ts u) := by
  unfold simulTermUpTo simulTermProg; rw [Program.eval_rec_succ]
  simp [simulTermStep, Program.k, Program.acc, Program.par]

instance simulUpToDef : Language.DefinableFunction₄ ℒₒᵣ (simulUpTo (V := V)) := by
  unfold simulUpTo; arith_def
instance simulTermUpToDef : Language.DefinableFunction₄ ℒₒᵣ (simulTermUpTo (V := V)) := by
  unfold simulTermUpTo; arith_def

/-! ### Clauses for the connectives -/

theorem simul_eqn (xs ts a b n : V) :
    simulUpTo n xs ts (eqn a b) = eqn (simulTermUpTo n xs ts a) (simulTermUpTo n xs ts b) := by
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih => rw [simulUpTo_succ, ih, sub_eqn, simulTermUpTo_succ, simulTermUpTo_succ]

theorem simul_neg (xs ts p n : V) :
    simulUpTo n xs ts (Code.neg p) = Code.neg (simulUpTo n xs ts p) := by
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih => rw [simulUpTo_succ, ih, Code.sub_neg, simulUpTo_succ]

theorem simul_and (xs ts p q n : V) :
    simulUpTo n xs ts (Code.and p q) = Code.and (simulUpTo n xs ts p) (simulUpTo n xs ts q) := by
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih => rw [simulUpTo_succ, ih, sub_and, simulUpTo_succ, simulUpTo_succ]

theorem simul_allQ_fresh (xs ts y q n : V) :
    (∀ i < n, nth xs i ≠ y) → simulUpTo n xs ts (allQ y q) = allQ y (simulUpTo n xs ts q) := by
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih =>
    intro h
    rw [simulUpTo_succ, ih (fun i hi => h i (lt_trans hi (by simp))), sub_allQ,
      if_neg (Ne.symm (h n (by simp))), simulUpTo_succ]

theorem simulTerm_succ (xs ts u n : V) :
    simulTermUpTo n xs ts (succ u) = succ (simulTermUpTo n xs ts u) := by
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih => rw [simulTermUpTo_succ, ih, sub_succ, simulTermUpTo_succ]

theorem simulTerm_add (xs ts u w n : V) :
    simulTermUpTo n xs ts (Code.add u w) = Code.add (simulTermUpTo n xs ts u) (simulTermUpTo n xs ts w) := by
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih => rw [simulTermUpTo_succ, ih, Code.sub_add, simulTermUpTo_succ, simulTermUpTo_succ]

theorem simulTerm_mul (xs ts u w n : V) :
    simulTermUpTo n xs ts (Code.mul u w) = Code.mul (simulTermUpTo n xs ts u) (simulTermUpTo n xs ts w) := by
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih => rw [simulTermUpTo_succ, ih, Code.sub_mul, simulTermUpTo_succ, simulTermUpTo_succ]

/-! ### Lookup on variables -/

/-- Closed terms are not changed. -/
theorem simulTerm_closed (xs ts : V) {u : V} (hu : Code.ClosedTerm u) (n : V) :
    simulTermUpTo n xs ts u = u := by
  induction n using paInd
  · unfold Code.ClosedTerm at hu; arith_def
  case z => simp
  case step n ih => rw [simulTermUpTo_succ, ih, hu]

/-- A variable outside the list is not changed. -/
theorem simulTerm_var_fresh (xs ts y n : V) :
    (∀ i < n, nth xs i ≠ y) → simulTermUpTo n xs ts (variableTerm y) = variableTerm y := by
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih =>
    intro h
    rw [simulTermUpTo_succ, ih (fun i hi => h i (lt_trans hi (by simp))), sub_variableTerm,
      if_neg (Ne.symm (h n (by simp)))]

/-- The variables `xs` are pairwise distinct below `n`. -/
def DistinctUpTo (n xs : V) : Prop := ∀ i < n, ∀ j < n, nth xs i = nth xs j → i = j
/-- The terms `ts` are closed below `n`. -/
def ClosedUpTo (n ts : V) : Prop := ∀ i < n, Code.ClosedTerm (nth ts i)

/-- With pairwise distinct variables and closed terms, `xs_i` is replaced by `ts_i`. -/
theorem simulTerm_var_hit (xs ts : V) (n : V) :
    DistinctUpTo n xs → ClosedUpTo n ts →
      ∀ i < n, simulTermUpTo n xs ts (variableTerm (nth xs i)) = nth ts i := by
  induction n using paInd
  · unfold DistinctUpTo ClosedUpTo Code.ClosedTerm; arith_def
  case z => intro _ _ i hi; simp at hi
  case step n ih =>
    intro hd hc i hi
    have hd' : DistinctUpTo n xs := fun a ha b hb => hd a (lt_trans ha (by simp)) b (lt_trans hb (by simp))
    have hc' : ClosedUpTo n ts := fun a ha => hc a (lt_trans ha (by simp))
    rw [simulTermUpTo_succ]
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with l | rfl
    · rw [ih hd' hc' i l, hc i hi]
    · rw [simulTerm_var_fresh xs ts (nth xs i) i
        (fun j hj e => absurd (hd j (lt_trans hj (by simp)) i hi e) (ne_of_lt hj)),
        sub_variableTerm, if_pos rfl]

/-! ### The code identity `H_m(s⃗, r) = L(s⃗, r)` -/

section lists
open Program
/-- `n ↦ (0, 1, …, n-1)`, the list of the first `n` variables. -/
noncomputable def idList (n : V) : V := tab k n 0
/-- `m ↦ (y₀, …, y_{m-1})`, the variable terms with `y_i` the variable `i`. -/
noncomputable def varList (n : V) : V := tab (varTerm k) n 0
end lists

@[simp] theorem len_idList (n : V) : len (idList n) = n := Program.len_tab ..
@[simp] theorem len_varList (n : V) : len (varList n) = n := Program.len_tab ..
theorem nth_idList {n i : V} (h : i < n) : nth (idList n) i = i := by
  rw [idList, Program.tab_entry _ _ _ _ h]; simp [Program.k]
theorem nth_varList {n i : V} (h : i < n) : nth (varList n) i = variableTerm i := by
  rw [varList, Program.tab_entry _ _ _ _ h]
  simp [Program.k, Program.varTerm, Program.tag, Code.variableTerm]

instance varListDef : Language.DefinableFunction₁ ℒₒᵣ (varList (V := V)) := by
  unfold varList; arith_def

/-- `H_m(y₀,…,y_{m-1},z) = ⋀_{i<m}(y_i = z)` with the pairwise distinct variables
`y_i = i` and `z = m`, left-associated like `L`. -/
noncomputable def H (m : V) : V := Lc (varList m) (variableTerm m)

/-- Substitution into the prefixes of a conjunction of equations `⋀ (V_i = Z)`, once
the entries are known to go to `s_i` and `Z` to `r`. -/
theorem simul_lpre (n xs ts m W Z s r : V)
    (hy : ∀ i < m, simulTermUpTo n xs ts (nth W i) = nth s i)
    (hz : simulTermUpTo n xs ts Z = r) :
    ∀ j, j < m → simulUpTo n xs ts (lpre W Z j) = lpre s r j := by
  intro j
  induction j using paInd
  · unfold simulUpTo lpre; arith_def
  case z =>
    intro h
    rw [lpre_zero, simul_eqn, hy 0 h, hz, lpre_zero]
  case step j ih =>
    intro h
    rw [lpre_succ, simul_and, ih (lt_trans (by simp) h), simul_eqn, hy _ h, hz, lpre_succ]

/-- The code identity of §4: simultaneous substitution of the closed tuple
`(s₀, …, s_{m-1}, r)` for `(y₀, …, y_{m-1}, z)` in `H_m` gives `L(s⃗, r)` literally,
for every internal `m = lh(s) > 0`. -/
theorem simul_H {s r : V} (hm : 0 < len s) (hs : ∀ i < len s, Code.ClosedTerm (nth s i))
    (hr : Code.ClosedTerm r) : simul (idList (len s + 1)) (concat s r) (H (len s)) = Lc s r := by
  have hd : DistinctUpTo (len s + 1) (idList (len s + 1)) := fun i hi j hj e => by
    rwa [nth_idList hi, nth_idList hj] at e
  have hts : ∀ i < len s + 1, nth (concat s r) i = if i < len s then nth s i else r := by
    intro i hi
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with l | rfl
    · rw [if_pos l, concat_nth_lt _ _ l]
    · rw [if_neg (_root_.lt_irrefl _), concat_nth_len]
  have hc : ClosedUpTo (len s + 1) (concat s r) := fun i hi => by
    rw [hts i hi]; split
    · exact hs i ‹_›
    · exact hr
  have hit : ∀ i < len s + 1, simulTermUpTo (len s + 1) (idList (len s + 1)) (concat s r)
      (variableTerm i) = nth (concat s r) i :=
    fun i hi => by simpa [nth_idList hi] using simulTerm_var_hit _ _ (len s + 1) hd hc i hi
  have hz : simulTermUpTo (len s + 1) (idList (len s + 1)) (concat s r) (variableTerm (len s)) = r := by
    rw [hit _ (by simp), hts _ (by simp), if_neg (_root_.lt_irrefl _)]
  have hy : ∀ i < len s, simulTermUpTo (len s + 1) (idList (len s + 1)) (concat s r)
      (variableTerm i) = nth s i :=
    fun i hi => by rw [hit i (lt_trans hi (by simp)), hts i (lt_trans hi (by simp)), if_pos hi]
  have m0 : len s ≠ 0 := pos_iff_ne_zero.mp hm
  rw [simul, len_idList, H, Lc_eq, Lc_eq, len_varList, if_neg m0, if_neg m0]
  exact simul_lpre _ _ _ _ _ _ s r (fun i hi => by rw [nth_varList hi]; exact hy i hi) hz _
    (tsub_lt_self hm one_pos)

end PropSnd.Hilbert.Simul
