import PropSnd.Hilbert.Induction

/-!
# Round 2 (G2): Gödel's β-table in an arbitrary model of PA

The reverse direction reads the lines of an internal proof through the bounded
relation of the core proof (§3):

    Entry(c,d,i,e)  ≡  e < 1+(i+1)d  ∧  ∃ q ≤ c [c = q(1+(i+1)d) + e].

Below, `(i+1)*d+1` is written for `1+(i+1)d`. `beta_table` constructs `c` and `d`
for every internal sequence and every bound `B` on its entries. The proof is
the Chinese remainder construction with the moduli `(i+1)d+1`, `d = M!`. The
needed modular inverses are explicit (`inverse_exists`), so no theory of primes
or gcd is required. All inductions are PA induction for arithmetic predicates
(`paInd`). No truth predicate occurs in this file.
-/

namespace PropSnd.Hilbert
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- The reading relation of the β-table (core proof §3, full paper Prop. 3.2). -/
def Entry (c d i e : V) : Prop := e < (i+1)*d+1 ∧ ∃ q ≤ c, c = q*((i+1)*d+1) + e

theorem modulus_pos (d i : V) : 0 < (i+1)*d+1 := by simp

theorem entry_iff (c d i e : V) : Entry c d i e ↔ e = c % ((i+1)*d+1) := by
  constructor
  · rintro ⟨he, q, -, rfl⟩
    exact (mod_mul_add_of_lt _ _ he).symm
  · rintro rfl
    refine ⟨mod_lt _ (modulus_pos d i), c / ((i+1)*d+1), div_le _ _, ?_⟩
    have := div_add_mod c ((i+1)*d+1)
    rw [mul_comm] at this
    exact this.symm

/-- The value of the table is unique. -/
theorem entry_unique {c d i e e' : V} (h : Entry c d i e) (h' : Entry c d i e') : e = e' :=
  ((entry_iff c d i e).mp h).trans ((entry_iff c d i e').mp h').symm

/-- The polynomial identity behind the explicit inverse (`grind` normalizes it
as a commutative semiring identity). -/
private theorem inverse_identity (i δ k : V) :
    (i+δ+1)*(i+δ+1)*k * ((i+δ+1)*(δ*k)) * ((i+1)*(δ*k)+1) +
        ((i+1)*(i+δ+1)*k + 1) * ((i+δ+1)*(δ*k)+1) =
      ((i+1)*(δ*k)+1) * ((i+δ+1)*(i+δ+1)*k) * ((i+δ+1)*(δ*k)+1) + 1 := by
  grind

/-- An explicit inverse of `(i+1)d+1` modulo `(j+1)d+1` when `0 < j-i` divides `d`:
with `j = i+δ` and `d = δk`, the inverse is `(j+1)²k · (j+1)d`. -/
theorem inverse_exists {d i j : V} (hij : i < j) (hd : 0 < d) (hdiv : (j - i) ∣ d) :
    ∃ w, (w * ((i+1)*d+1)) % ((j+1)*d+1) = 1 := by
  obtain ⟨δ, rfl⟩ : ∃ δ, j = i + δ := ⟨j - i, (add_tsub_cancel_of_le hij.le).symm⟩
  rw [add_tsub_cancel_left] at hdiv
  obtain ⟨k, rfl⟩ := hdiv
  have pos : 0 < (i+δ+1)*(δ*k)+1 := modulus_pos _ _
  have one_lt : 1 < (i+δ+1)*(δ*k)+1 := by
    have : 0 < (i+δ+1)*(δ*k) := mul_pos (by simp) hd
    simpa using this
  refine ⟨(i+δ+1)*(i+δ+1)*k * ((i+δ+1)*(δ*k)), ?_⟩
  have e3 := congrArg (· % ((i+δ+1)*(δ*k)+1)) (inverse_identity i δ k)
  simp only at e3
  rwa [mod_add_mul _ _ pos, mod_mul_add _ _ pos, mod_eq_self_of_lt one_lt] at e3

/-- The identity used in the CRT step (`grind`, commutative semiring normalization
with the three hypotheses). -/
private theorem crt_expand (c μ r w Q e : V) (h1 : c = μ * (c / μ) + c % μ)
    (h2 : w * Q = μ * (w * Q / μ) + 1) (hr : c % μ + r = e + μ) :
    c + w * r * Q = (c / μ + r * (w * Q / μ) + 1) * μ + e := by
  grind

theorem le_factorial (b : V) : b ≤ factorial b := by
  rcases zero_or_succ b with rfl | ⟨n, rfl⟩
  · simp
  · rw [factorial_succ]
    exact le_mul_of_one_le_right (zero_le _) (pos_iff_one_le.mp (factorial_pos n))

/-- `c` has the residues `nth s i` modulo `(i+1)d+1` for all `i < n`. -/
def CrtReads (s d n c : V) : Prop := ∀ i < n, c % ((i+1)*d+1) = nth s i
/-- `Q` is divisible by `(i+1)d+1` for all `i < n`. -/
def CrtKills (d n Q : V) : Prop := ∀ i < n, Q % ((i+1)*d+1) = 0
/-- `Q` is invertible modulo `(j+1)d+1` for all `n ≤ j < m`. -/
def CrtInvertible (d m n Q : V) : Prop := ∀ j < m, n ≤ j → ∃ w, (w * Q) % ((j+1)*d+1) = 1

instance crtReadsDef : Language.DefinableRel₄ ℒₒᵣ (CrtReads (V := V)) := by
  unfold CrtReads; arith_def
instance crtKillsDef : Language.DefinableRel₃ ℒₒᵣ (CrtKills (V := V)) := by
  unfold CrtKills; arith_def
instance crtInvertibleDef : Language.DefinableRel₄ ℒₒᵣ (CrtInvertible (V := V)) := by
  unfold CrtInvertible; arith_def

/-- The Chinese remainder construction for the moduli `(i+1)d+1`, `i < m`, by PA
induction on `n` for an arithmetic predicate. -/
private theorem crt (s m d : V) (hd : 0 < d)
    (hdiv : ∀ δ, 0 < δ → δ < m → δ ∣ d) (hsmall : ∀ i < m, nth s i < (i+1)*d+1) :
    ∀ n, n ≤ m → ∃ c Q : V, CrtReads s d n c ∧ CrtKills d n Q ∧ CrtInvertible d m n Q := by
  have one_lt : ∀ j : V, 1 < (j+1)*d+1 := fun j => by
    have : 0 < (j+1)*d := mul_pos (by simp) hd
    simpa using this
  intro n
  induction n using paInd
  · arith_def
  case z =>
    intro _
    refine ⟨0, 1, fun i hi => by simp at hi, fun i hi => by simp at hi, fun j _ _ => ⟨1, ?_⟩⟩
    rw [mul_one]; exact mod_eq_self_of_lt (one_lt j)
  case step n ih =>
    intro hn
    have nm : n < m := succ_le_iff_lt.mp hn
    obtain ⟨c, Q, hc, hQ, hinv⟩ := ih (le_of_lt nm)
    obtain ⟨w₀, hw₀⟩ := hinv n nm le_rfl
    let μ := (n+1)*d+1
    have pos : 0 < μ := modulus_pos d n
    let e := nth s n
    have he : e < μ := hsmall n nm
    let r := e + μ - c % μ
    have hr : c % μ + r = e + μ :=
      add_tsub_cancel_of_le ((mod_lt c pos).le.trans le_add_self)
    refine ⟨c + w₀ * r * Q, Q * μ, ?_, ?_, ?_⟩
    · intro i hi
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with lt | rfl
      · have dvd : (i+1)*d+1 ∣ w₀ * r * Q :=
          Dvd.dvd.mul_left (mod_eq_zero_iff_dvd.mp (hQ i lt)) _
        rw [mod_add_remove_right_of_dvd dvd (modulus_pos d i)]
        exact hc i lt
      · have h1 : c = μ * (c / μ) + c % μ := (div_add_mod c μ).symm
        have h2 : w₀ * Q = μ * (w₀ * Q / μ) + 1 := by
          have := div_add_mod (w₀ * Q) μ
          rw [hw₀] at this; exact this.symm
        have expand : c + w₀ * r * Q = (c / μ + r * (w₀ * Q / μ) + 1) * μ + e :=
          crt_expand c μ r w₀ Q e h1 h2 hr
        change (c + w₀ * r * Q) % μ = e
        rw [expand, mod_mul_add_of_lt _ _ he]
    · intro i hi
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with lt | rfl
      · exact mod_eq_zero_iff_dvd.mpr
          (Dvd.dvd.mul_right (mod_eq_zero_iff_dvd.mp (hQ i lt)) _)
      · exact mod_mul_self_left _ _
    · intro j hj nj
      have lt : n < j := succ_le_iff_lt.mp nj
      obtain ⟨w, hw⟩ := hinv j hj (le_of_lt lt)
      have hδ : (j - n) ∣ d := hdiv _ (tsub_pos_of_lt lt) (lt_of_le_of_lt tsub_le_self hj)
      obtain ⟨w', hw'⟩ := inverse_exists lt hd hδ
      refine ⟨w * w', ?_⟩
      have posj := modulus_pos d j
      show (w * w' * (Q * ((n+1)*d+1))) % ((j+1)*d+1) = 1
      rw [mul_mul_mul_comm, mod_mul posj, hw, hw', mul_one]
      exact mod_eq_self_of_lt (one_lt j)

/-- Gödel's β-lemma, in every model of PA: every internal sequence `s` whose
entries are at most `B` is read by `Entry` from some parameters `c, d`. -/
theorem beta_table (s B : V) (hB : ∀ i < len s, nth s i ≤ B) :
    ∃ c d : V, ∀ i < len s, Entry c d i (nth s i) := by
  let M := len s + B + 1
  let d := factorial M
  have hd : 0 < d := factorial_pos M
  have hBd : B < d := lt_of_lt_of_le (lt_succ_iff_le.mpr le_add_self) (le_factorial M)
  have hdiv : ∀ δ, 0 < δ → δ < len s → δ ∣ d := by
    intro δ pos lt
    obtain ⟨t, ht⟩ := factorial_multiple M δ pos (le_add_right (le_add_right lt.le))
    exact ⟨t, ht⟩
  have hsmall : ∀ i < len s, nth s i < (i+1)*d+1 := by
    intro i hi
    have : d ≤ (i+1)*d := le_mul_of_one_le_left (zero_le _) (by simp)
    exact lt_of_le_of_lt ((hB i hi).trans (hBd.le.trans this)) (by simp)
  obtain ⟨c, -, hc, -, -⟩ := crt s (len s) d hd hdiv hsmall (len s) le_rfl
  exact ⟨c, d, fun i hi => (entry_iff _ _ _ _).mpr (hc i hi).symm⟩

end PropSnd.Hilbert
