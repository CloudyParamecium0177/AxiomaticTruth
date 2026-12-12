import PropSnd.Hilbert.ObjectBase

/-!
# Round 3: the term-pair recursion of §4 and its values

Paper §4 (`polynomial`), displays (poly-pair), (poly-cancellation), (poly-zero),
(poly-baseline), (poly-equality).

All term codes take the plugged-in term `z` as an argument. The formula codes of the
selector use `z = x = variableTerm 0` (the fresh variable `x`); substitution of a
closed term `t` for `x` gives the same construction with `z = t`
(`sub_P`, `sub_R`, …). This is a literal code identity, proved by PA induction.

* `pq i k z = ⟪P_{i,k}(z), Q_{i,k}(z)⟫`: `(P_{i,0}, Q_{i,0}) = (S0, 0)`; at stage
  `k = i` the pair is unchanged, otherwise
  `P_{i,k+1} = z·P_{i,k} + k̄·Q_{i,k}` and `Q_{i,k+1} = z·Q_{i,k} + k̄·P_{i,k}`.
* `sumS b e j z = (…((0 + Q_{k₀,b}) + Q_{k₁,b}) + …)` over `k < j`, `k ≠ e`, in
  increasing order (left-associated, starting from the term `0`).
* `R b z = sumS b b b z = Σ_{k<b} Q_{k,b}(z)`, `A b i z = P_{i,b}(z) + sumS b i b z`.

Results: `cancellation` (poly-cancellation), `zero_char` (poly-zero),
`value_R_decomp` (decomposition of the full sum), `poly_equality` (poly-equality),
and closedness, substitution and evaluation identities for every closed term, for
all (possibly nonstandard) `b`, `i`, `k`.
-/

namespace PropSnd.Hilbert.Poly
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open Code

section programs
open Program

@[simp] theorem interp_addTerm {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (p q : Program) (v : V) :
    (Program.addTerm p q).eval v = Code.add (p.eval v) (q.eval v) := by
  simp [Program.addTerm, Program.tag, Code.add]
@[simp] theorem interp_mulTerm {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (p q : Program) (v : V) :
    (Program.mulTerm p q).eval v = Code.mul (p.eval v) (q.eval v) := by
  simp [Program.mulTerm, Program.tag, Code.mul]
@[simp] theorem interp_succTerm {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (p : Program) (v : V) :
    (Program.succTerm p).eval v = Code.succ (p.eval v) := by
  simp [Program.succTerm, Program.tag, Code.succ]

/-- One stage of the term-pair recursion; parameter `⟪i, z⟫`. -/
def pqStep : Program :=
  .condEq k (.fst par) acc
    (.pair (.addTerm (.mulTerm (.snd par) (.fst acc)) (.mulTerm (.num k) (.snd acc)))
           (.addTerm (.mulTerm (.snd par) (.snd acc)) (.mulTerm (.num k) (.fst acc))))

/-- `⟪k, ⟪i, z⟫⟫ ↦ ⟪P_{i,k}(z), Q_{i,k}(z)⟫`. -/
def pqP : Program := .recN (.pair (.succTerm .zero) .zero) pqStep

/-- One step of the sum; parameter `⟪b, ⟪e, z⟫⟫`. Adds `Q_{k,b}(z)` unless `k = e`. -/
def sumStep : Program :=
  .condEq k (.fst (.snd par)) acc
    (.addTerm acc (.snd (.call pqP (.pair (.fst par) (.pair k (.snd (.snd par)))))))

/-- `⟪j, ⟪b, ⟪e, z⟫⟫⟫ ↦ Σ_{k<j, k≠e} Q_{k,b}(z)`. -/
def sumP : Program := .recN .zero sumStep

end programs

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- `⟪P_{i,k}(z), Q_{i,k}(z)⟫`. -/
noncomputable def pq (i k z : V) : V := pqP.eval ⟪k, ⟪i, z⟫⟫
noncomputable def P (i k z : V) : V := π₁ (pq i k z)
noncomputable def Q (i k z : V) : V := π₂ (pq i k z)
/-- `Σ_{k<j, k≠e} Q_{k,b}(z)`. -/
noncomputable def sumS (b e j z : V) : V := sumP.eval ⟪j, ⟪b, ⟪e, z⟫⟫⟫
/-- `R(z) = Σ_{k<b} Q_{k,b}(z)`. -/
noncomputable def R (b z : V) : V := sumS b b b z
/-- `A_i(z) = P_{i,b}(z) + Σ_{k<b, k≠i} Q_{k,b}(z)`. -/
noncomputable def A (b i z : V) : V := Code.add (P i b z) (sumS b i b z)

theorem pq_zero (i z : V) : pq i 0 z = ⟪Code.succ 0, 0⟫ := by simp [pq, pqP]

theorem pq_succ (i k z : V) :
    pq i (k+1) z = if k = i then pq i k z else
      ⟪Code.add (Code.mul z (P i k z)) (Code.mul (num k) (Q i k z)),
       Code.add (Code.mul z (Q i k z)) (Code.mul (num k) (P i k z))⟫ := by
  simp [pq, pqP, pqStep, P, Q, Program.k, Program.acc, Program.par]

theorem P_zero (i z : V) : P i 0 z = Code.succ 0 := by simp [P, pq_zero]
theorem Q_zero (i z : V) : Q i 0 z = 0 := by simp [Q, pq_zero]

theorem P_succ (i k z : V) : P i (k+1) z = if k = i then P i k z else
    Code.add (Code.mul z (P i k z)) (Code.mul (num k) (Q i k z)) := by
  by_cases h : k = i <;> simp [P, pq_succ, h]
theorem Q_succ (i k z : V) : Q i (k+1) z = if k = i then Q i k z else
    Code.add (Code.mul z (Q i k z)) (Code.mul (num k) (P i k z)) := by
  by_cases h : k = i <;> simp [Q, pq_succ, h]

theorem sumS_zero (b e z : V) : sumS b e 0 z = 0 := by simp [sumS, sumP]

theorem sumS_succ (b e j z : V) :
    sumS b e (j+1) z = if j = e then sumS b e j z else Code.add (sumS b e j z) (Q j b z) := by
  simp [sumS, sumP, sumStep, Q, pq, Program.k, Program.acc, Program.par]

/-! ### Substitution -/

/-- Replacing a variable by `r` inside the pair recursion acts on the plugged-in
term only, provided it leaves `z`-independent parts alone. -/
theorem sub_pq (y r z : V) (k i : V) :
    replaceTerm y r (P i k z) = P i k (replaceTerm y r z) ∧
    replaceTerm y r (Q i k z) = Q i k (replaceTerm y r z) := by
  induction k using paInd
  · unfold P Q pq; arith_def
  case z => simp [P_zero, Q_zero]
  case step k ih =>
    rw [P_succ, Q_succ, P_succ, Q_succ]
    by_cases h : k = i
    · rw [if_pos h, if_pos h, if_pos h, if_pos h]; exact ih
    · rw [if_neg h, if_neg h, if_neg h, if_neg h]
      refine ⟨?_, ?_⟩ <;> simp only [Code.sub_add, Code.sub_mul, Code.sub_num, ih.1, ih.2]

theorem sub_sumS (y r b e z : V) (j : V) :
    replaceTerm y r (sumS b e j z) = sumS b e j (replaceTerm y r z) := by
  induction j using paInd
  · unfold sumS; arith_def
  case z => simp [sumS_zero]
  case step j ih =>
    rw [sumS_succ, sumS_succ]
    by_cases h : j = e
    · rw [if_pos h, if_pos h]; exact ih
    · rw [if_neg h, if_neg h, Code.sub_add, ih, (sub_pq y r z b j).2]

theorem sub_R (y r b z : V) : replaceTerm y r (R b z) = R b (replaceTerm y r z) := sub_sumS ..

theorem sub_A (y r b i z : V) : replaceTerm y r (A b i z) = A b i (replaceTerm y r z) := by
  simp [A, (sub_pq y r z b i).1, sub_sumS]

/-- The fresh variable `x`. -/
noncomputable abbrev x0 : V := variableTerm 0

theorem sub_x0_self (t : V) : replaceTerm 0 t (x0 : V) = t := by simp

theorem sub_x0_other {y : V} (hy : y ≠ 0) (r : V) : replaceTerm y r (x0 : V) = x0 := by
  simp [Ne.symm hy]

theorem closed_of_sub {f : V → V} (h : ∀ y r z, replaceTerm y r (f z) = f (replaceTerm y r z))
    {t : V} (ht : ClosedTerm t) : ClosedTerm (f t) := fun y r => by rw [h, ht]

theorem closed_A (b i : V) {t : V} (ht : ClosedTerm t) : ClosedTerm (A b i t) :=
  closed_of_sub (fun y r z => sub_A y r b i z) ht
theorem closed_R (b : V) {t : V} (ht : ClosedTerm t) : ClosedTerm (R b t) :=
  closed_of_sub (fun y r z => sub_R y r b z) ht

/-! ### Values -/

theorem val_P_succ (i k z : V) : value (P i (k+1) z) =
    if k = i then value (P i k z) else value z * value (P i k z) + k * value (Q i k z) := by
  rw [P_succ]; split <;> simp
theorem val_Q_succ (i k z : V) : value (Q i (k+1) z) =
    if k = i then value (Q i k z) else value z * value (Q i k z) + k * value (P i k z) := by
  rw [Q_succ]; split <;> simp

/-- (poly-cancellation). -/
theorem cancellation (a k p q : V) : a*p + k*q = a*q + k*p ↔ a = k ∨ p = q := by
  constructor
  · intro h
    rcases le_total a k with le | le
    · obtain ⟨d, rfl⟩ := le_iff_exists_add.mp le
      rcases eq_or_ne d 0 with rfl | hd
      · left; simp
      · right
        have : d*q = d*p := by
          have e : a*p + a*q + d*q = a*q + a*p + d*p := by
            calc a*p + a*q + d*q = a*p + (a+d)*q := by rw [add_mul]; ac_rfl
              _ = a*q + (a+d)*p := h
              _ = a*q + a*p + d*p := by rw [add_mul]; ac_rfl
          rw [add_comm (a*q) (a*p)] at e
          exact add_left_cancel e
        exact (mul_left_cancel₀ hd this).symm
    · obtain ⟨d, rfl⟩ := le_iff_exists_add.mp le
      rcases eq_or_ne d 0 with rfl | hd
      · left; simp
      · right
        have : d*p = d*q := by
          have e : k*p + d*p + k*q = k*q + d*q + k*p := by
            calc k*p + d*p + k*q = (k+d)*p + k*q := by rw [add_mul]
              _ = (k+d)*q + k*p := h
              _ = k*q + d*q + k*p := by rw [add_mul]
          have e' : (k*p + k*q) + d*p = (k*p + k*q) + d*q := by
            calc (k*p + k*q) + d*p = k*p + d*p + k*q := by ac_rfl
              _ = k*q + d*q + k*p := e
              _ = (k*p + k*q) + d*q := by ac_rfl
          exact add_left_cancel e'
        exact mul_left_cancel₀ hd this
  · rintro (rfl | rfl)
    · exact add_comm _ _
    · rfl

/-- (poly-zero): `P_{i,j}[a] = Q_{i,j}[a]` iff `a = k` for some `k < j` with `k ≠ i`. -/
theorem zero_char (i t : V) (j : V) :
    value (P i j t) = value (Q i j t) ↔ ∃ k < j, k ≠ i ∧ value t = k := by
  induction j using paInd
  · unfold P Q pq; arith_def
  case z => simp [P_zero, Q_zero]
  case step j ih =>
    rw [val_P_succ, val_Q_succ]
    by_cases h : j = i
    · rw [if_pos h, if_pos h, ih]
      constructor
      · rintro ⟨k, hk, ne, e⟩; exact ⟨k, lt_trans hk (by simp), ne, e⟩
      · rintro ⟨k, hk, ne, e⟩
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp (h ▸ hk)) with lt | rfl
        · exact ⟨k, h ▸ lt, ne, e⟩
        · exact absurd rfl ne
    · rw [if_neg h, if_neg h, cancellation, ih]
      constructor
      · rintro (e | ⟨k, hk, ne, e⟩)
        · exact ⟨j, by simp, h, e⟩
        · exact ⟨k, lt_trans hk (by simp), ne, e⟩
      · rintro ⟨k, hk, ne, e⟩
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hk) with lt | rfl
        · exact Or.inr ⟨k, lt, ne, e⟩
        · exact Or.inl e

/-- Decomposition of the full sum into the omitted term and the remaining sum
(the induction statement, without `if`). -/
theorem value_sum_decomp' (b e t : V) (j : V) : j ≤ b →
    (e < j → value (sumS b b j t) = value (Q e b t) + value (sumS b e j t)) ∧
    (¬ e < j → value (sumS b b j t) = value (sumS b e j t)) := by
  induction j using paInd
  · unfold sumS Q pq; arith_def
  case z => intro _; simp [sumS_zero]
  case step j ih =>
    intro hj
    have jb : j < b := lt_of_lt_of_le (by simp) hj
    obtain ⟨ih1, ih2⟩ := ih (le_of_lt jb)
    rw [sumS_succ, sumS_succ, if_neg (ne_of_lt jb), val_add]
    by_cases h : j = e
    · subst h
      rw [if_pos rfl, ih2 (_root_.lt_irrefl _)]
      exact ⟨fun _ => add_comm _ _, fun n => absurd (by simp) n⟩
    · rw [if_neg h, val_add]
      by_cases lt : e < j
      · rw [ih1 lt]
        exact ⟨fun _ => add_assoc _ _ _, fun n => absurd (lt_trans lt (by simp)) n⟩
      · have nlt : ¬ e < j + 1 := by
          intro l; rcases lt_or_eq_of_le (lt_succ_iff_le.mp l) with l | e'
          · exact lt l
          · exact h e'.symm
        rw [ih2 lt]
        exact ⟨fun l => absurd l nlt, fun _ => rfl⟩

theorem value_sum_decomp {b e t : V} (he : e < b) :
    value (sumS b b b t) = value (Q e b t) + value (sumS b e b t) :=
  (value_sum_decomp' b e t b le_rfl).1 he

/-- (poly-equality): for `a = val t < b` and `i < b`, `A_i[a] = R[a]` iff `i ≠ a`. -/
theorem poly_equality {b i t : V} (hi : i < b) (ha : value t < b) :
    value (A b i t) = value (R b t) ↔ i ≠ value t := by
  rw [A, R, val_add, value_sum_decomp hi, add_comm (value (Q i b t)), add_comm (value (P i b t)),
    add_left_cancel_iff, zero_char]
  constructor
  · rintro ⟨k, _, ne, e⟩; rw [e]; exact Ne.symm ne
  · intro ne; exact ⟨value t, ha, Ne.symm ne, rfl⟩

end PropSnd.Hilbert.Poly
