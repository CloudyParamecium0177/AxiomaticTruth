import PropSnd.Hilbert.Polynomial
import PropSnd.Hilbert.Derived

/-!
# Round 3: the formula codes of §4

* `Lc s r = L(s⃗, r) = ⋀_{i<m} (s_i = r)`, left-associated
  (`((s₀=r) ∧ (s₁=r)) ∧ …`), for an internal list `s` of any length `m > 0`;
  `Lc s r = (0=0)` on the empty list (used only for `B_a` with `b = 1`).
  `lpre s r j` is its prefix with `j+1` conjuncts.
* `E b i z = (A_i(z) = R(z))`, the branches `β_i(z) = ¬E_i(z) ∧ φ_i`, the
  prefix disjunctions `cpre σ z j = β₀ ∨ … ∨ β_j` (left-associated), and
  `Csel σ z = C_σ(z)`.
* `body σ = (x < b̄) ∧ C_σ(x)` with `x < b̄` the round-2 formula
  `∃w (x + Sw = b̄)`, and `Dsel σ = ∃x body(σ)`, or `0≠0` on the empty list.
* `wl b t a`: the internal list `(A_i(t))_{i<b, i≠a}` (length `b-1`), and
  `Bsel b t a = B_a(t) = L((A_i(t))_{i≠a}, R(t))`, which is `(0=0)` for `b = 1`.

Substitution of a closed term `t` for `x` is a literal code identity
(`sub_body`), and all codes are sentences when they should be (`sent_*`), for all
internal lengths.
-/

namespace PropSnd.Hilbert.Poly
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open Code

section programs
open Program

/-- `⟪j, ⟪s, r⟫⟫ ↦ (s₀=r) ∧ … ∧ (s_j=r)`, left-associated. -/
def lpreP : Program :=
  .recN (.eqn (.entry (.fst .arg) .zero) (.snd .arg))
    (.conj acc (.eqn (.entry (.fst par) (.plus k .one)) (.snd par)))

/-- `⟪s, r⟫ ↦ L(s, r)` (`0=0` on the empty list). -/
def LcP : Program :=
  .condEq (.length (.fst .arg)) .zero (.eqn .zero .zero)
    (.call lpreP (.pair (.minus (.length (.fst .arg)) .one) .arg))

/-- `A_i(z)` from programs for `b`, `i`, `z`. -/
def AP (b i z : Program) : Program :=
  .addTerm (.fst (.call pqP (.pair b (.pair i z)))) (.call sumP (.pair b (.pair b (.pair i z))))
/-- `R(z)` from programs for `b`, `z`. -/
def RP (b z : Program) : Program := .call sumP (.pair b (.pair b (.pair b z)))
/-- `β_i(z) = ¬(A_i(z) = R(z)) ∧ σ_i`, with `b = lh(σ)`. -/
def betaP (s i z : Program) : Program :=
  .conj (.neg (.eqn (AP (.length s) i z) (RP (.length s) z))) (.entry s i)
/-- `⟪j, ⟪σ, z⟫⟫ ↦ β₀(z) ∨ … ∨ β_j(z)`, left-associated. -/
def cpreP : Program :=
  .recN (betaP (.fst .arg) .zero (.snd .arg))
    (.disj acc (betaP (.fst par) (.plus k .one) (.snd par)))
/-- `⟪σ, z⟫ ↦ C_σ(z)`. -/
def CselP : Program := .call cpreP (.pair (.minus (.length (.fst .arg)) .one) .arg)
/-- `σ ↦ D(σ)`. -/
def DselP : Program :=
  .condEq (.length .arg) .zero (.neg (.eqn .zero .zero))
    (.exQ .zero (.conj (Program.bound (.varTerm .zero) (.length .arg))
      (.call CselP (.pair .arg (.varTerm .zero)))))

/-- The index of the `j`-th wrong branch: `j` if `j < a`, else `j+1`;
parameter `⟪b, ⟪t, a⟫⟫`. -/
def idxP : Program :=
  .condEq (.minus (.plus k .one) (.snd (.snd par))) .zero k (.plus k .one)
/-- `⟪b, ⟪t, a⟫⟫ ↦ (A_i(t))_{i<b, i≠a}`. -/
def wlP : Program :=
  .call (.recN .zero (.snoc acc (AP (.fst par) idxP (.fst (.snd par)))))
    (.pair (.minus (.fst .arg) .one) .arg)

end programs

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

noncomputable def lpre (s r j : V) : V := lpreP.eval ⟪j, ⟪s, r⟫⟫
noncomputable def Lc (s r : V) : V := LcP.eval ⟪s, r⟫
noncomputable def E (b i z : V) : V := Code.eqn (A b i z) (R b z)
noncomputable def beta (σ i z : V) : V := Code.and (Code.neg (E (len σ) i z)) (nth σ i)
noncomputable def cpre (σ z j : V) : V := cpreP.eval ⟪j, ⟪σ, z⟫⟫
noncomputable def Csel (σ z : V) : V := cpre σ z (len σ - 1)
noncomputable def body (σ : V) : V := Code.and (bound x0 (len σ)) (Csel σ x0)
noncomputable def Dsel (σ : V) : V := DselP.eval σ
noncomputable def idx (a j : V) : V := if j < a then j else j + 1
noncomputable def wl (b t a : V) : V := wlP.eval ⟪b, ⟪t, a⟫⟫
noncomputable def Bsel (b t a : V) : V := Lc (wl b t a) (R b t)

@[simp] theorem eval_AP (b i z : Program) (v : V) :
    (AP b i z).eval v = A (b.eval v) (i.eval v) (z.eval v) := by
  simp [AP, A, P, pq, sumS]
@[simp] theorem eval_RP (b z : Program) (v : V) : (RP b z).eval v = R (b.eval v) (z.eval v) := by
  simp [RP, R, sumS]
@[simp] theorem eval_betaP (s i z : Program) (v : V) :
    (betaP s i z).eval v = beta (s.eval v) (i.eval v) (z.eval v) := by
  simp [betaP, beta, E]

theorem lpre_zero (s r : V) : lpre s r 0 = Code.eqn (nth s 0) r := by simp [lpre, lpreP]
theorem lpre_succ (s r j : V) :
    lpre s r (j+1) = Code.and (lpre s r j) (Code.eqn (nth s (j+1)) r) := by
  simp [lpre, lpreP, Program.acc, Program.par, Program.k]

theorem Lc_eq (s r : V) : Lc s r = if len s = 0 then zeroEq else lpre s r (len s - 1) := by
  simp [Lc, LcP, lpre, zeroEq]

theorem cpre_zero (σ z : V) : cpre σ z 0 = beta σ 0 z := by simp [cpre, cpreP]
theorem cpre_succ (σ z j : V) : cpre σ z (j+1) = Code.or (cpre σ z j) (beta σ (j+1) z) := by
  simp [cpre, cpreP, Program.acc, Program.par, Program.k]

theorem eval_bound (t b : Program) (v : V) :
    (Program.bound t b).eval v = bound (t.eval v) (b.eval v) := by
  simp [Program.bound, Program.exQ, Program.allQ, Program.tag, bound, boundEq, Code.exQ, Code.allQ]

theorem Dsel_eq (σ : V) : Dsel σ = if len σ = 0 then Code.neg zeroEq else exQ 0 (body σ) := by
  simp only [Dsel, DselP, Program.eval_condEq, Program.eval_length, Program.eval_arg,
    Program.eval_zero]
  split
  · simp [zeroEq]
  · simp [Program.exQ, Program.allQ, Program.tag, Code.exQ, Code.allQ, eval_bound, body, CselP,
      Csel, cpre]

theorem idx_eval (b t a j acc : V) : idxP.eval ⟪j, ⟪acc, ⟪b, ⟪t, a⟫⟫⟫⟫ = idx a j := by
  have key : (j + 1 - a = 0) ↔ j < a := by rw [sub_eq_zero_iff_le]; exact succ_le_iff_lt
  simp only [idxP, Program.k, Program.par, Program.eval_condEq, Program.eval_minus,
    Program.eval_plus, Program.eval_one, Program.eval_zero, Program.eval_fst, Program.eval_snd,
    Program.eval_arg, pi₁_pair, pi₂_pair, idx, key]

theorem wl_tab (b t a : V) :
    wl b t a = Program.tab (AP (.fst Program.par) idxP (.fst (.snd Program.par))) (b - 1) ⟪b, ⟪t, a⟫⟫ := by
  simp [wl, wlP, Program.tab]

theorem len_wl (b t a : V) : len (wl b t a) = b - 1 := by rw [wl_tab]; simp

theorem nth_wl {b t a j : V} (hj : j < b - 1) : nth (wl b t a) j = A b (idx a j) t := by
  rw [wl_tab, Program.tab_entry _ _ _ _ hj]
  simp [Program.par, idx_eval]

theorem idx_lt {a b j : V} (hj : j < b - 1) : idx a j < b := by
  unfold idx; split
  · exact lt_of_lt_of_le hj tsub_le_self
  · exact lt_tsub_iff_right.mp hj

theorem idx_ne (a j : V) : idx a j ≠ a := by
  unfold idx; split
  · exact ne_of_lt ‹_›
  · intro e; exact ‹¬ j < a› (e ▸ by simp)

/-- Every wrong index has its position in the list `wl`. -/
theorem idx_surj {a b i : V} (ha : a < b) (hi : i < b) (ne : i ≠ a) : ∃ j < b - 1, idx a j = i := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · refine ⟨i, ?_, by simp [idx, lt]⟩
    exact lt_of_lt_of_le lt (le_tsub_of_add_le_right (succ_le_iff_lt.mpr ha))
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := by
      rcases zero_or_succ i with rfl | ⟨j, e⟩
      · exact absurd gt (by simp)
      · exact ⟨j, e⟩
    refine ⟨j, lt_tsub_iff_right.mpr hi, ?_⟩
    have : ¬ j < a := fun h => (lt_iff_succ_le.mp h).not_gt gt
    simp [idx, this]

/-! ### Substitution -/

theorem sub_lpre {s r : V} (x u : V) (hs : ∀ i < len s, ClosedTerm (nth s i)) (hr : ClosedTerm r)
    (j : V) : j < len s → replace x u (lpre s r j) = lpre s r j := by
  induction j using paInd
  · unfold lpre; arith_def
  case z => intro h; simp [lpre_zero, hs 0 h x u, hr x u]
  case step j ih =>
    intro h
    rw [lpre_succ, sub_and, ih (lt_trans (by simp) h), sub_eqn, hs _ h x u, hr x u]

theorem sent_Lc {s r : V} (hs : ∀ i < len s, ClosedTerm (nth s i)) (hr : ClosedTerm r) :
    Sent (Lc s r) := by
  intro x u
  rw [Lc_eq]; split
  · simp [zeroEq]
  · exact sub_lpre x u hs hr _ (tsub_lt_self (pos_iff_ne_zero.mpr ‹_›) one_pos)

theorem sub_E (y u b i z : V) : replace y u (E b i z) = E b i (replaceTerm y u z) := by
  simp [E, sub_A, sub_R]

theorem sub_beta {σ : V} (hσ : SentSeq σ) (y u i z : V) :
    replace y u (beta σ i z) = beta σ i (replaceTerm y u z) := by
  simp [beta, sub_E, sentEntry hσ i y u]

theorem sub_cpre {σ : V} (hσ : SentSeq σ) (y u z : V) (j : V) :
    replace y u (cpre σ z j) = cpre σ (replaceTerm y u z) j := by
  induction j using paInd
  · unfold cpre; arith_def
  case z => simp [cpre_zero, sub_beta hσ]
  case step j ih => rw [cpre_succ, cpre_succ, sub_or, ih, sub_beta hσ]

theorem sub_Csel {σ : V} (hσ : SentSeq σ) (y u z : V) :
    replace y u (Csel σ z) = Csel σ (replaceTerm y u z) := sub_cpre hσ y u z _

theorem sent_Csel {σ t : V} (hσ : SentSeq σ) (ht : ClosedTerm t) : Sent (Csel σ t) := by
  intro y u; rw [sub_Csel hσ, ht y u]

theorem sent_E (b i : V) {t : V} (ht : ClosedTerm t) : Sent (E b i t) := by
  intro y u; rw [sub_E, ht y u]

theorem sent_beta {σ : V} (hσ : SentSeq σ) (i : V) {t : V} (ht : ClosedTerm t) :
    Sent (beta σ i t) := by
  intro y u; rw [sub_beta hσ, ht y u]

theorem sent_cpre {σ : V} (hσ : SentSeq σ) {t : V} (ht : ClosedTerm t) (j : V) :
    Sent (cpre σ t j) := by
  intro y u; rw [sub_cpre hσ, ht y u]

/-- `x < b̄` with a closed term for `x`. -/
theorem sub_bound_x0 (t b : V) : replace 0 t (bound x0 b) = bound t b := by
  simp [bound, boundEq]

theorem bound_only' {t : V} (ht : ClosedTerm t) (b : V) : Only 1 (boundEq t b) := by
  intro y u hy; simp [boundEq, ht y u, Ne.symm hy]

theorem sent_bound {t : V} (ht : ClosedTerm t) (b : V) : Sent (bound t b) :=
  sent_ex (bound_only' ht b)

theorem sub_boundEq' {t : V} (ht : ClosedTerm t) (b u : V) :
    replace 1 u (boundEq t b) = Code.eqn (Code.add t (Code.succ u)) (num b) := by
  simp [boundEq, ht 1 u]

theorem sub_body {σ : V} (hσ : SentSeq σ) (t : V) :
    replace 0 t (body σ) = Code.and (bound t (len σ)) (Csel σ t) := by
  simp [body, sub_bound_x0, sub_Csel hσ]

theorem body_only {σ : V} (hσ : SentSeq σ) : Only 0 (body σ) := by
  intro y u hy
  rw [body, sub_and, sub_Csel hσ, sub_x0_other hy]
  congr 1
  by_cases e : (1:V) = y
  · simp [bound, e]
  · simp [bound, boundEq, e, Ne.symm hy]

theorem sent_Dsel {σ : V} (hσ : SentSeq σ) : Sent (Dsel σ) := by
  rw [Dsel_eq]; split
  · exact sentNeg _ sentZeroEq
  · exact sent_ex (body_only hσ)

theorem sent_body_inst {σ t : V} (hσ : SentSeq σ) (ht : ClosedTerm t) :
    Sent (replace 0 t (body σ)) := by
  rw [sub_body hσ]; exact sentAnd _ _ (sent_bound ht _) (sent_Csel hσ ht)

theorem closed_wl (b : V) {t : V} (ht : ClosedTerm t) (a : V) :
    ∀ j < len (wl b t a), ClosedTerm (nth (wl b t a) j) := by
  intro j hj; rw [len_wl] at hj; rw [nth_wl hj]; exact closed_A _ _ ht

theorem sent_Bsel (b : V) {t : V} (ht : ClosedTerm t) (a : V) : Sent (Bsel b t a) :=
  sent_Lc (closed_wl b ht a) (closed_R b ht)

end PropSnd.Hilbert.Poly
