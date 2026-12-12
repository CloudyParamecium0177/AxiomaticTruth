import PropSnd.Hilbert.Regularity
import PropSnd.Hilbert.LogicalTree

/-!
# Round 5 (R5-a): simultaneous substitution at a binder; free variables and sentencehood

Two syntactic facts about the round-4 internal simultaneous substitution
`simulUpTo n xs ts θ` (lists of any internal length), in an arbitrary model of PA.

**Deletion of the bound variable** (paper 3, "A regular target": "At a binder, its bound
variable is removed from both substitution lists"). `delX y n xs ts`, `delT y n xs ts` are
the internal lists obtained from the first `n` entries of `xs`, `ts` by deleting the
positions `i` with `xs_i = y`, order kept (`delPair` is one primitive recursion).
* `simul_allQ_del`: `(∀y q)[ts/xs] = ∀y (q[delT/delX])`.
* `delX_spec`, `del_complete`, `delX_distinct`, `delT_closed`: the deleted lists consist
  exactly of the pairs `(xs_i, ts_i)`, `i < n`, `xs_i ≠ y`; distinctness and closedness
  are inherited.

**Free variables and sentencehood**. Paper 3's
`REG(P)` asks that the variable list contain all free variables of `θ`; paper 2 and
`Simul.Reg` ask that the substitution results be sentences. For closed terms these
coincide:
* `sent_simul_iff`: if `ts_0, …, ts_{n-1}` are closed, then
  `Sent(θ[ts/xs]) ↔ ∀ v (FreeIn v θ → ∃ i < n, xs_i = v)`.
  `FreeIn v θ` is the round-2 definition `∃ r, θ[r/v] ≠ θ`. Distinctness of `xs` is not
  needed. The proof uses `freeIn_replace_iff`: substituting a closed term for another
  variable neither creates nor removes free occurrences of `v`.
* `freeIn_allQ_iff`: `FreeIn v (∀y p) ↔ v ≠ y ∧ FreeIn v p`.
All inductions are PA inductions on codes or on list positions, for arithmetic
predicates; no truth predicate occurs.
-/

namespace PropSnd.Witness
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Hilbert.Simul
open Code

open private subFormulaTest from PropSnd.Arithmetic.Legality

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-! ### Deleting a variable from the substitution lists -/

section programs
open Program

/-- Step on `⟪k, ⟪acc, ⟪y, ⟪xs, ts⟫⟫⟫⟫`: keep `acc` if `xs_k = y`, else append
`(xs_k, ts_k)` to both lists of `acc = ⟪xs', ts'⟫`. -/
def delStep : Program :=
  let y := fst par
  let xs := fst (snd par)
  let ts := snd (snd par)
  condEq (entry xs k) y acc (pair (snoc (fst acc) (entry xs k)) (snoc (snd acc) (entry ts k)))

def delProg : Program := recN (pair zero zero) delStep

end programs

/-- The pair of deleted lists after the first `n` positions. -/
noncomputable def delPair (y n xs ts : V) : V := delProg.eval ⟪n, ⟪y, ⟪xs, ts⟫⟫⟫
noncomputable def delX (y n xs ts : V) : V := π₁ (delPair y n xs ts)
noncomputable def delT (y n xs ts : V) : V := π₂ (delPair y n xs ts)

instance delPairDef : Language.DefinableFunction₄ ℒₒᵣ (delPair (V := V)) := by
  unfold delPair; arith_def

instance delXDef : Language.DefinableFunction₄ ℒₒᵣ (delX (V := V)) := by
  unfold delX; arith_def
instance delTDef : Language.DefinableFunction₄ ℒₒᵣ (delT (V := V)) := by
  unfold delT; arith_def

@[simp] theorem delPair_zero (y xs ts : V) : delPair y 0 xs ts = ⟪0, 0⟫ := by
  simp [delPair, delProg]

theorem delPair_succ (y n xs ts : V) :
    delPair y (n + 1) xs ts =
      if nth xs n = y then delPair y n xs ts
      else ⟪concat (delX y n xs ts) (nth xs n), concat (delT y n xs ts) (nth ts n)⟫ := by
  unfold delPair delProg
  rw [Program.eval_rec_succ]
  simp [delStep, Program.k, Program.acc, Program.par, delX, delT, delPair, delProg]

@[simp] theorem delX_zero (y xs ts : V) : delX y 0 xs ts = 0 := by simp [delX]
@[simp] theorem delT_zero (y xs ts : V) : delT y 0 xs ts = 0 := by simp [delT]

theorem delX_succ (y n xs ts : V) :
    delX y (n + 1) xs ts = if nth xs n = y then delX y n xs ts else concat (delX y n xs ts) (nth xs n) := by
  by_cases e : nth xs n = y
  · simp [delX, delPair_succ, e]
  · simp [delX, delPair_succ, e]

theorem delT_succ (y n xs ts : V) :
    delT y (n + 1) xs ts = if nth xs n = y then delT y n xs ts else concat (delT y n xs ts) (nth ts n) := by
  by_cases e : nth xs n = y
  · simp [delT, delPair_succ, e]
  · simp [delT, delPair_succ, e]

theorem len_delX_le (y xs ts : V) : ∀ n : V, len (delX y n xs ts) ≤ n := by
  intro n
  induction n using paInd
  · arith_def
  case z => simp
  case step m ihm =>
    rw [delX_succ]; split_ifs
    · exact le_trans ihm (by simp)
    · simpa using ihm

theorem len_delX_eq (y xs ts : V) : ∀ n : V, len (delX y n xs ts) = len (delT y n xs ts) := by
  intro n
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih =>
    rw [delX_succ, delT_succ]
    split_ifs
    · exact ih
    · simp [ih]

/-- Every entry of the deleted lists is a pair `(xs_i, ts_i)` with `i < n`, `xs_i ≠ y`,
at a position at most `i`. -/
theorem delX_spec (y xs ts : V) : ∀ n : V, ∀ j < len (delX y n xs ts),
    ∃ i < n, j ≤ i ∧ nth xs i ≠ y ∧ nth (delX y n xs ts) j = nth xs i ∧ nth (delT y n xs ts) j = nth ts i := by
  intro n
  induction n using paInd
  · arith_def
  case z => intro j hj; simp at hj
  case step n ih =>
    intro j hj
    have lt1 : n < n + 1 := by simp
    rw [delX_succ] at hj
    by_cases e : nth xs n = y
    · rw [if_pos e] at hj
      obtain ⟨i, hi, hji, hne, h1, h2⟩ := ih j hj
      refine ⟨i, lt_trans hi lt1, hji, hne, ?_, ?_⟩
      · rw [delX_succ, if_pos e]; exact h1
      · rw [delT_succ, if_pos e]; exact h2
    · rw [if_neg e, len_concat] at hj
      have hl := len_delX_eq y xs ts n
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with l | rfl
      · obtain ⟨i, hi, hji, hne, h1, h2⟩ := ih j l
        refine ⟨i, lt_trans hi lt1, hji, hne, ?_, ?_⟩
        · rw [delX_succ, if_neg e, concat_nth_lt _ _ l]; exact h1
        · rw [delT_succ, if_neg e, concat_nth_lt _ _ (hl ▸ l)]; exact h2
      · refine ⟨n, lt1, ?_, e, ?_, ?_⟩
        · exact len_delX_le y xs ts n
        · rw [delX_succ, if_neg e, concat_nth_len]
        · rw [delT_succ, if_neg e, hl, concat_nth_len]

/-- Every position `i < n` with `xs_i ≠ y` occurs in the deleted lists. -/
theorem del_complete (y xs ts : V) : ∀ n : V, ∀ i < n, nth xs i ≠ y →
    ∃ j < len (delX y n xs ts), nth (delX y n xs ts) j = nth xs i ∧ nth (delT y n xs ts) j = nth ts i := by
  intro n
  induction n using paInd
  · arith_def
  case z => intro i hi; simp at hi
  case step n ih =>
    intro i hi hne
    have hl := len_delX_eq y xs ts n
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with l | rfl
    · obtain ⟨j, hj, h1, h2⟩ := ih i l hne
      by_cases e : nth xs n = y
      · refine ⟨j, ?_, ?_, ?_⟩
        · rw [delX_succ, if_pos e]; exact hj
        · rw [delX_succ, if_pos e]; exact h1
        · rw [delT_succ, if_pos e]; exact h2
      · refine ⟨j, ?_, ?_, ?_⟩
        · rw [delX_succ, if_neg e, len_concat]; exact lt_trans hj (by simp)
        · rw [delX_succ, if_neg e, concat_nth_lt _ _ hj]; exact h1
        · rw [delT_succ, if_neg e, concat_nth_lt _ _ (hl ▸ hj)]; exact h2
    · refine ⟨len (delX y i xs ts), ?_, ?_, ?_⟩
      · rw [delX_succ, if_neg hne, len_concat]; simp
      · rw [delX_succ, if_neg hne, concat_nth_len]
      · rw [delT_succ, if_neg hne, hl, concat_nth_len]

theorem delT_closed {y xs ts n : V} (hc : ClosedUpTo n ts) : ClosedUpTo (len (delX y n xs ts)) (delT y n xs ts) := by
  intro j hj
  obtain ⟨i, hi, -, -, -, h2⟩ := delX_spec y xs ts n j hj
  rw [h2]; exact hc i hi

theorem delX_distinct {y xs ts n : V} (hd : DistinctUpTo n xs) :
    DistinctUpTo (len (delX y n xs ts)) (delX y n xs ts) := by
  have mono : ∀ m : V, m ≤ n → DistinctUpTo (len (delX y m xs ts)) (delX y m xs ts) := by
    intro m
    induction m using paInd
    · unfold DistinctUpTo; arith_def
    case z => intro _ j hj; simp at hj
    case step m ih =>
      intro hm j hj j' hj' e
      have mlt : m < n := lt_of_lt_of_le (by simp) hm
      by_cases ex : nth xs m = y
      · rw [delX_succ, if_pos ex] at hj hj' e
        exact ih (le_of_lt mlt) j hj j' hj' e
      · rw [delX_succ, if_neg ex] at hj hj' e
        rw [len_concat] at hj hj'
        -- an old entry is `xs_i` with `i < m`; the new entry is `xs_m`
        have old : ∀ k < len (delX y m xs ts), nth (concat (delX y m xs ts) (nth xs m)) k ≠
            nth (concat (delX y m xs ts) (nth xs m)) (len (delX y m xs ts)) := by
          intro k hk e'
          rw [concat_nth_lt _ _ hk, concat_nth_len] at e'
          obtain ⟨i, hi, -, -, h1, -⟩ := delX_spec y xs ts m k hk
          rw [h1] at e'
          exact absurd (hd i (lt_trans hi mlt) m mlt e') (ne_of_lt hi)
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with l | rfl <;>
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj') with l' | rfl
        · rw [concat_nth_lt _ _ l, concat_nth_lt _ _ l'] at e
          exact ih (le_of_lt mlt) j l j' l' e
        · exact absurd e (old j l)
        · exact absurd e.symm (old j' l')
        · rfl
  exact mono n le_rfl

/-! ### The binder lemma -/

/-- **Deletion at a binder**: `(∀y q)[ts/xs] = ∀y (q[delT/delX])`, for arbitrary codes. -/
theorem simul_allQ_del (y q xs ts : V) : ∀ n : V,
    simulUpTo n xs ts (allQ y q) = allQ y (simul (delX y n xs ts) (delT y n xs ts) q) := by
  intro n
  induction n using paInd
  · unfold simul; arith_def
  case z => simp [simul]
  case step n ih =>
    rw [simulUpTo_succ, ih, Code.sub_allQ]
    by_cases e : nth xs n = y
    · rw [if_pos e.symm, delX_succ, delT_succ, if_pos e, if_pos e]
    · rw [if_neg (Ne.symm e), delX_succ, delT_succ, if_neg e, if_neg e]
      congr 1
      unfold simul
      rw [len_concat, Tree.simulUpTo_concat rfl (len_delX_eq y xs ts n).symm]

theorem simul_allQ_del_list (y q xs ts : V) :
    simul xs ts (allQ y q) = allQ y (simul (delX y (len xs) xs ts) (delT y (len xs) xs ts) q) :=
  simul_allQ_del y q xs ts (len xs)

/-! ### Free variables -/

theorem freeIn_iff_zero (v f : V) : FreeIn v f ↔ replace v 0 f ≠ f := by
  constructor
  · rintro ⟨r, hr⟩ h0
    exact hr (subFormulaTest f v r (Or.inl h0))
  · intro h; exact ⟨0, h⟩

theorem sent_iff_not_freeIn (f : V) : Sent f ↔ ∀ v, ¬ FreeIn v f := by
  constructor
  · rintro h v ⟨r, hr⟩; exact hr (h v r)
  · intro h v r
    by_contra hr; exact h v ⟨r, hr⟩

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

/-- A substitution for `x ≠ v` does not identify terms that differ at `v`. -/
private theorem cancelTerm {x v t : V} (hxv : x ≠ v) :
    ∀ u, replaceTerm x t (replaceTerm v 0 u) = replaceTerm x t u → replaceTerm v 0 u = u := by
  apply paStrong
  · arith_def
  intro u ih h
  rcases termCases u with rfl | ⟨y, rfl⟩ | ⟨u, rfl⟩ | ⟨u, w, rfl⟩ | ⟨u, w, rfl⟩
  · simp
  · by_cases e : y = v
    · subst e
      simp only [Code.sub_variableTerm, if_true, Code.sub_zero, if_neg (Ne.symm hxv)] at h
      exact absurd h.symm (variableTerm_ne_zero y)
    · simp [e]
  · simp only [Code.sub_succ] at h ⊢
    rw [ih u (lt_succT u) (succ_inj h)]
  · simp only [Code.sub_add] at h ⊢
    obtain ⟨h1, h2⟩ := add_inj h
    rw [ih u (lt_addL u w) h1, ih w (lt_addR u w) h2]
  · simp only [Code.sub_mul] at h ⊢
    obtain ⟨h1, h2⟩ := mul_inj h
    rw [ih u (lt_mulL u w) h1, ih w (lt_mulR u w) h2]

private theorem cancelFormula {x v t : V} (hxv : x ≠ v) :
    ∀ f, replace x t (replace v 0 f) = replace x t f → replace v 0 f = f := by
  apply paStrong
  · arith_def
  intro f ih h
  rcases formulaCases f with ⟨a, b, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨y, p, rfl⟩
  · simp only [Code.sub_eqn] at h ⊢
    obtain ⟨h1, h2⟩ := eqn_inj h
    rw [cancelTerm hxv a h1, cancelTerm hxv b h2]
  · simp only [Code.sub_neg] at h ⊢
    rw [ih p (lt_negF p) (neg_inj h)]
  · simp only [Code.sub_and] at h ⊢
    obtain ⟨h1, h2⟩ := and_inj h
    rw [ih p (lt_andL p q) h1, ih q (lt_andR p q) h2]
  · by_cases ev : y = v
    · subst ev; simp
    · rw [Code.sub_allQ, if_neg ev] at h ⊢
      by_cases ex : y = x
      · rw [Code.sub_allQ, if_pos ex, Code.sub_allQ, if_pos ex] at h
        exact h
      · rw [Code.sub_allQ, if_neg ex, Code.sub_allQ, if_neg ex] at h
        rw [ih p (lt_allQF y p) (allQ_inj h).2]

/-- Substituting a closed term for a variable `x ≠ v` neither creates nor removes free
occurrences of `v`. -/
theorem freeIn_replace_iff {x v t : V} (hxv : x ≠ v) (ht : Code.ClosedTerm t) (f : V) :
    FreeIn v (replace x t f) ↔ FreeIn v f := by
  rw [freeIn_iff_zero, freeIn_iff_zero, Subst.replace_comm (Ne.symm hxv) (fun _ _ => Code.sub_zero _ _) ht]
  constructor
  · intro h h0; exact h (by rw [h0])
  · intro h h'; exact h (cancelFormula hxv f h')

theorem freeIn_allQ_iff (v y p : V) : FreeIn v (allQ y p) ↔ v ≠ y ∧ FreeIn v p := by
  rw [freeIn_iff_zero, freeIn_iff_zero, Code.sub_allQ]
  by_cases e : y = v
  · subst e; simp
  · rw [if_neg e]
    simp only [ne_eq, Ne.symm e, not_false_eq_true, true_and]
    constructor
    · intro h h'; exact h (by rw [h'])
    · intro h h'; exact h (allQ_inj h').2

/-- Free occurrences of a variable outside the list survive the simultaneous
substitution of closed terms. -/
theorem freeIn_simul_fresh {v xs ts : V} (f : V) : ∀ n : V, (∀ i < n, nth xs i ≠ v) →
    ClosedUpTo n ts → (FreeIn v (simulUpTo n xs ts f) ↔ FreeIn v f) := by
  intro n
  induction n using paInd
  · unfold ClosedUpTo Code.ClosedTerm; simp only [freeIn_iff_zero]; arith_def
  case z => intro _ _; simp
  case step n ih =>
    intro hx hc
    rw [simulUpTo_succ, freeIn_replace_iff (hx n (by simp)) (hc n (by simp)),
      ih (fun i hi => hx i (lt_trans hi (by simp))) (fun i hi => hc i (lt_trans hi (by simp)))]

/-- A variable in the list is not free after the simultaneous substitution of closed
terms. -/
theorem not_freeIn_simul_mem {xs ts : V} (f : V) : ∀ n : V, ClosedUpTo n ts →
    ∀ i < n, ¬ FreeIn (nth xs i) (simulUpTo n xs ts f) := by
  intro n
  induction n using paInd
  · unfold ClosedUpTo Code.ClosedTerm; simp only [freeIn_iff_zero]; arith_def
  case z => intro _ i hi; simp at hi
  case step n ih =>
    intro hc i hi
    have hc' : ClosedUpTo n ts := fun j hj => hc j (lt_trans hj (by simp))
    rw [simulUpTo_succ, freeIn_iff_zero, not_not]
    by_cases e : nth xs n = nth xs i
    · rw [← e]; exact Subst.replace_replace_same (hc n (by simp)) 0 _
    · have l : i < n := lt_of_le_of_ne (lt_succ_iff_le.mp hi) (fun h => e (h ▸ rfl))
      rw [Subst.replace_comm (Ne.symm e) (fun _ _ => Code.sub_zero _ _) (hc n (by simp))]
      have := ih hc' i l
      rw [freeIn_iff_zero, not_not] at this
      rw [this]

/-- **D4**: for closed terms, the substitution result is a sentence exactly when the
variable list covers the free variables. -/
theorem sent_simulUpTo_iff {xs ts n : V} (hc : ClosedUpTo n ts) (f : V) :
    Sent (simulUpTo n xs ts f) ↔ ∀ v, FreeIn v f → ∃ i < n, nth xs i = v := by
  rw [sent_iff_not_freeIn]
  constructor
  · intro h v hv
    by_contra hn
    push_neg at hn
    exact h v ((freeIn_simul_fresh f n hn hc).mpr hv)
  · intro h v hv
    by_cases hm : ∃ i < n, nth xs i = v
    · obtain ⟨i, hi, rfl⟩ := hm
      exact not_freeIn_simul_mem f n hc i hi hv
    · push_neg at hm
      exact absurd ((freeIn_simul_fresh f n hm hc).mp hv) (fun hf => by
        obtain ⟨i, hi, e⟩ := h v hf; exact hm i hi e)

theorem sent_simul_iff {xs ts : V} (hc : ClosedUpTo (len xs) ts) (f : V) :
    Sent (simul xs ts f) ↔ ∀ v, FreeIn v f → ∃ i < len xs, nth xs i = v :=
  sent_simulUpTo_iff hc f

end PropSnd.Witness
