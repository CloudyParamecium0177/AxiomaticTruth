import PropSnd.Hilbert.Object

/-!
# Round 5 (N5): transfer of bounded induction along a definable function

Paper 2, proof of Proposition `witness-classes`, from "It remains to transfer bounded
induction" to "This proves `IΔ₀(T')`" (the β-table route, decision D3); paper 3 §3
("Both definitions above have the form `Sent(e) ∧ T(h(e))` …").

Model level, in an arbitrary model `V` of PA. `IDelta0 P` is the induction scheme for
every bounded formula of `BFormula` with raw truth atoms read by `P` and a
standard-length parameter list: exactly the meaning in a model of the object-level
scheme `inductionRaw` (`Object.models_inductionSentenceRaw`).

**Main result.** `idelta0_transfer`: let `h : V → V` be any function with a definable
graph (`Language.DefinableFunction₁ ℒₒᵣ h`; Foundation's definability, parameters
allowed, no complexity bound on the graph) and let `T'(e) ↔ T(h(e))` for every `e`.
Then `IΔ₀(T)` implies `IΔ₀(T')`. No `Program` is required of `h`.

**Proof, as in paper 2.** Fix a bounded formula `δ` (a `BFormula`), parameters `e⃗`
and an endpoint `N`.
* `qb δ M` (external recursion on `δ`): every argument queried by a truth atom while
  evaluating `δ` on an environment bounded by `M` is below `qb δ M`; at a bounded
  quantifier the box grows by the bound of its term (`tb`). Take `M = N + Σe⃗`,
  `Q = qb δ M`.
* PA induction on `n` (a formula with the graph of `h`, no truth predicate) gives an
  internal sequence `s` of length `Q` with `s_i = h(i)` (`table_exists`); its entries
  are at most `B = s`; Gödel's β-lemma (`beta_table`, round 2) gives `c, d` with
  `Entry(c,d,i,s_i)` for `i < Q`.
* `star δ` replaces each atom `T'(t)` by `∃z<B+1 (Entry(c,d,t,z) ∧ T(z))`, where `Entry`
  is the fixed bounded formula `entryF`; the result is again a `BFormula`, i.e. a
  `Δ₀(T)` formula. The graph of `h` does not occur in it, whatever its complexity.
  `star_iff` (external induction on `δ`): on environments bounded by `M`, `star δ`
  under `T` agrees with `δ` under `T'`.
* `IΔ₀(T)` is applied to `x ≤ N → star δ (x, e⃗, c, d, B, N)`.

The proof uses the truth predicate only through the given instance of `IΔ₀(T)`;
there is no arithmetic induction on a formula containing `T` or `T'`.
-/

namespace PropSnd.Witness
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- `IΔ₀(P)` in a model: the instances of the induction scheme for every bounded formula,
truth atoms read by `P`, every standard-length list of parameters. -/
def IDelta0 (P : V → Prop) : Prop :=
  ∀ (k : ℕ) (p : BFormula (k+1)) (e : Fin k → V), p.holdsRaw P (adjoin 0 (packV e)) →
    (∀ x, p.holdsRaw P (adjoin x (packV e)) → p.holdsRaw P (adjoin (x+1) (packV e))) →
      ∀ x, p.holdsRaw P (adjoin x (packV e))

/-- `IDelta0` is the meaning of the object-level scheme `inductionRaw`. -/
theorem idelta0_iff_models (T : V → Prop) :
    IDelta0 T ↔ ∀ (k : ℕ) (p : BFormula (k+1)), (expanded T).toStruc ⊧ inductionSentenceRaw p := by
  simp only [IDelta0, models_inductionSentenceRaw]

/-! ### Terms: values, lifting, shifting, bounds -/

@[simp] theorem bval_var (i : Fin n) (ρ : V) : (BTerm.var i).val ρ = nth ρ ((i.val : ℕ) : V) := by
  simp [BTerm.val, BTerm.compile]
@[simp] theorem bval_zero (ρ : V) : (BTerm.zero : BTerm n).val ρ = 0 := by
  simp [BTerm.val, BTerm.compile]
@[simp] theorem bval_succ (t : BTerm n) (ρ : V) : (BTerm.succ t).val ρ = t.val ρ + 1 := by
  simp [BTerm.val, BTerm.compile]
@[simp] theorem bval_add (t u : BTerm n) (ρ : V) : (BTerm.add t u).val ρ = t.val ρ + u.val ρ := by
  simp [BTerm.val, BTerm.compile]
@[simp] theorem bval_mul (t u : BTerm n) (ρ : V) : (BTerm.mul t u).val ρ = t.val ρ * u.val ρ := by
  simp [BTerm.val, BTerm.compile]

/-- Weakening a term to a context with four more variables at the end. -/
def tup : BTerm n → BTerm (n+4)
  | .var i => .var (Fin.castAdd 4 i)
  | .zero => .zero
  | .succ t => .succ (tup t)
  | .add t u => .add (tup t) (tup u)
  | .mul t u => .mul (tup t) (tup u)

@[simp] theorem bval_tup (t : BTerm n) (ρ : V) : (tup t).val ρ = t.val ρ := by
  induction t with
  | var i => simp [tup]
  | zero => simp [tup]
  | succ t ih => simp [tup, ih]
  | add t u ih ih' => simp [tup, ih, ih']
  | mul t u ih ih' => simp [tup, ih, ih']

/-- Shifting a term under one new bound variable. -/
def tsh : BTerm n → BTerm (n+1)
  | .var i => .var i.succ
  | .zero => .zero
  | .succ t => .succ (tsh t)
  | .add t u => .add (tsh t) (tsh u)
  | .mul t u => .mul (tsh t) (tsh u)

@[simp] theorem bval_tsh (t : BTerm n) (a ρ : V) : (tsh t).val (adjoin a ρ) = t.val ρ := by
  induction t with
  | var i => simp [tsh, Nat.cast_succ]
  | zero => simp [tsh]
  | succ t ih => simp [tsh, ih]
  | add t u ih ih' => simp [tsh, ih, ih']
  | mul t u ih ih' => simp [tsh, ih, ih']

/-- A bound for the value of a term on environments whose first `n` entries are `≤ M`. -/
def tb : BTerm n → V → V
  | .var _, M => M
  | .zero, _ => 0
  | .succ t, M => tb t M + 1
  | .add t u, M => tb t M + tb u M
  | .mul t u, M => tb t M * tb u M

/-- The first `n` entries of `ρ` are at most `M`. -/
def EnvLe (n : ℕ) (ρ M : V) : Prop := ∀ i : ℕ, i < n → nth ρ (i : V) ≤ M

theorem val_le_tb (t : BTerm n) {ρ M : V} (h : EnvLe n ρ M) : t.val ρ ≤ tb t M := by
  induction t with
  | var i => simpa [tb] using h i.val i.isLt
  | zero => simp [tb]
  | succ t ih => simpa [tb] using ih
  | add t u ih ih' => simpa [tb] using add_le_add ih ih'
  | mul t u ih ih' => simpa [tb] using mul_le_mul ih ih' (zero_le _) (zero_le _)

theorem envLe_adjoin {n : ℕ} {ρ M a : V} (h : EnvLe n ρ M) (ha : a ≤ M) : EnvLe (n+1) (adjoin a ρ) M := by
  intro i hi
  cases i with
  | zero => simpa using ha
  | succ j => simpa [Nat.cast_succ] using h j (by omega)

theorem envLe_mono {n : ℕ} {ρ M M' : V} (h : EnvLe n ρ M) (hM : M ≤ M') : EnvLe n ρ M' :=
  fun i hi => (h i hi).trans hM

/-- Terms read only the first `n` entries of the environment. -/
theorem bval_congr (t : BTerm n) {ρ ρ' : V} (h : ∀ i : ℕ, i < n → nth ρ (i : V) = nth ρ' (i : V)) :
    t.val ρ = t.val ρ' := by
  induction t with
  | var i => simpa using h i.val i.isLt
  | zero => simp
  | succ t ih => simp [ih]
  | add t u ih ih' => simp [ih, ih']
  | mul t u ih ih' => simp [ih, ih']

/-- Bounded formulas read only the first `n` entries of the environment. -/
theorem holdsRaw_env_congr (P : V → Prop) : ∀ {n : ℕ} (p : BFormula n) {ρ ρ' : V},
    (∀ i : ℕ, i < n → nth ρ (i : V) = nth ρ' (i : V)) → (p.holdsRaw P ρ ↔ p.holdsRaw P ρ') := by
  intro n p
  induction p with
  | eqt t u => intro ρ ρ' h; simp [BFormula.holdsRaw, bval_congr t h, bval_congr u h]
  | less t u => intro ρ ρ' h; simp [BFormula.holdsRaw, bval_congr t h, bval_congr u h]
  | truth t => intro ρ ρ' h; simp [BFormula.holdsRaw, bval_congr t h]
  | neg p ih => intro ρ ρ' h; simp [BFormula.holdsRaw, ih h]
  | conj p q ih ih' => intro ρ ρ' h; simp [BFormula.holdsRaw, ih h, ih' h]
  | exLt t p ih =>
    intro ρ ρ' h
    simp only [BFormula.holdsRaw, bval_congr t h]
    refine exists_congr fun i => and_congr_right fun _ => ih ?_
    intro j hj
    cases j with
    | zero => simp
    | succ j => simpa [Nat.cast_succ] using h j (by omega)

/-! ### The table-reading formula and the replacement `δ ↦ δ*` -/

/-- `Entry(c,d,i,e)` as a fixed bounded formula over terms:
`e < (i+1)d+1 ∧ ∃q<c+1, c = q((i+1)d+1) + e`. -/
def entryF (c d i e : BTerm m) : BFormula m :=
  .conj (.less e (.succ (.mul (.succ i) d)))
    (.exLt (.succ c) (.eqt (tsh c) (.add (.mul (.var 0) (.succ (.mul (.succ (tsh i)) (tsh d)))) (tsh e))))

theorem entryF_holds (P : V → Prop) (c d i e : BTerm m) (ρ : V) :
    (entryF c d i e).holdsRaw P ρ ↔ Entry (c.val ρ) (d.val ρ) (i.val ρ) (e.val ρ) := by
  simp [entryF, BFormula.holdsRaw, Entry, lt_succ_iff_le]

/-- Parameter positions in the context `n + 4`: `c, d, B` (the fourth is the endpoint
`N`, unused by `star`). -/
def pc (n : ℕ) : BTerm (n+4) := .var ⟨n, by omega⟩
def pd (n : ℕ) : BTerm (n+4) := .var ⟨n+1, by omega⟩
def pB (n : ℕ) : BTerm (n+4) := .var ⟨n+2, by omega⟩

/-- `δ*`: each atom `T'(t)` becomes `∃z<B+1 (Entry(c,d,t,z) ∧ T(z))`. -/
def star : {n : ℕ} → BFormula n → BFormula (n+4)
  | _, .eqt t u => .eqt (tup t) (tup u)
  | _, .less t u => .less (tup t) (tup u)
  | n, .truth t =>
    .exLt (.succ (pB n)) (.conj (entryF (tsh (pc n)) (tsh (pd n)) (tsh (tup t)) (.var 0)) (.truth (.var 0)))
  | _, .neg p => .neg (star p)
  | _, .conj p q => .conj (star p) (star q)
  | _, .exLt t p => .exLt (tup t) (star p)

/-- The query bound: on environments bounded by `M`, every argument of a truth atom of
`δ` is below `qb δ M`. -/
def qb : {n : ℕ} → BFormula n → V → V
  | _, .eqt _ _, _ => 0
  | _, .less _ _, _ => 0
  | _, .truth t, M => tb t M + 1
  | _, .neg p, M => qb p M
  | _, .conj p q, M => qb p M + qb q M
  | _, .exLt t p, M => qb p (M + tb t M)

/-- **Correctness of the replacement** (external induction on the fixed formula). -/
theorem star_iff {T T' : V → Prop} {c d B Q : V}
    (tab : ∀ y < Q, ((∃ z < B + 1, Entry c d y z ∧ T z) ↔ T' y)) :
    ∀ {n : ℕ} (p : BFormula n) (M ρ : V), EnvLe n ρ M → qb p M ≤ Q →
      nth ρ ((n : ℕ) : V) = c → nth ρ ((n + 1 : ℕ) : V) = d → nth ρ ((n + 2 : ℕ) : V) = B →
        ((star p).holdsRaw T ρ ↔ p.holdsRaw T' ρ) := by
  intro n p
  induction p with
  | eqt t u => intro M ρ _ _ _ _ _; simp [star, BFormula.holdsRaw]
  | less t u => intro M ρ _ _ _ _ _; simp [star, BFormula.holdsRaw]
  | @truth n t =>
    intro M ρ hρ hQ hc hd hB
    have hlt : t.val ρ < Q := lt_of_lt_of_le (lt_succ_iff_le.mpr (val_le_tb t hρ)) hQ
    show _ ↔ T' (t.val ρ)
    rw [← tab _ hlt]
    simp only [star, BFormula.holdsRaw, entryF_holds, bval_succ, bval_tsh, bval_tup, bval_var,
      pB, pc, pd, Fin.val_zero, Nat.cast_zero, nth_adjoin_zero, hc, hd, hB]
  | neg p ih =>
    intro M ρ hρ hQ hc hd hB
    simp only [star, BFormula.holdsRaw]
    exact (ih M ρ hρ hQ hc hd hB).not
  | conj p q ih ih' =>
    intro M ρ hρ hQ hc hd hB
    simp only [star, BFormula.holdsRaw]
    have h1 : qb p M ≤ Q := le_trans le_self_add hQ
    have h2 : qb q M ≤ Q := le_trans le_add_self hQ
    exact and_congr (ih M ρ hρ h1 hc hd hB) (ih' M ρ hρ h2 hc hd hB)
  | @exLt n t p ih =>
    intro M ρ hρ hQ hc hd hB
    simp only [star, BFormula.holdsRaw, bval_tup]
    refine exists_congr fun i => and_congr_right fun hi => ?_
    have hle : i ≤ M + tb t M := le_trans (le_of_lt (lt_of_lt_of_le hi (val_le_tb t hρ))) le_add_self
    refine ih (M + tb t M) (adjoin i ρ) (envLe_adjoin (envLe_mono hρ le_self_add) hle) hQ ?_ ?_ ?_
    · rw [Nat.cast_succ, nth_adjoin_succ]; exact hc
    · rw [Nat.cast_succ (n+1), nth_adjoin_succ]; exact hd
    · show nth (adjoin i ρ) (((n + 2) + 1 : ℕ) : V) = B
      rw [Nat.cast_succ, nth_adjoin_succ]; exact hB

/-! ### Tables of a definable function -/

/-- PA induction (no truth predicate) gives the internal table of `h` on `[0, n)`. -/
theorem table_exists (h : V → V) [Language.DefinableFunction₁ ℒₒᵣ h] :
    ∀ n : V, ∃ s, len s = n ∧ ∀ i < n, nth s i = h i := by
  intro n
  induction n using paInd
  · definability
  case z => exact ⟨0, by simp, fun i hi => absurd hi (by simp)⟩
  case step n ih =>
    obtain ⟨s, hs, hv⟩ := ih
    refine ⟨concat s (h n), by simp [hs], fun i hi => ?_⟩
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hi | rfl
    · rw [concat_nth_lt _ _ (hs ▸ hi), hv i hi]
    · exact concat_nth_len' _ _ hs

/-! ### Sum of a standard-length parameter list -/

/-- Sum of a standard-length list. -/
def vsum : {k : ℕ} → (Fin k → V) → V
  | 0, _ => 0
  | _+1, e => e 0 + vsum (fun i => e i.succ)

theorem le_vsum : ∀ {k : ℕ} (e : Fin k → V) (i : Fin k), e i ≤ vsum e
  | 0, _, i => i.elim0
  | _+1, e, i => by
    cases i using Fin.cases with
    | zero => exact le_self_add
    | succ j => exact le_trans (le_vsum (fun i => e i.succ) j) le_add_self

/-! ### The transfer -/

/-- **Transfer of bounded induction.** For any function `h` with a definable graph, if
`T'(e) ↔ T(h(e))` for all `e`, then `IΔ₀(T)` implies `IΔ₀(T')`. -/
theorem idelta0_transfer {T T' : V → Prop} (h : V → V) [Language.DefinableFunction₁ ℒₒᵣ h]
    (hT : ∀ e, T' e ↔ T (h e)) (ind : IDelta0 T) : IDelta0 T' := by
  intro k p e base step N
  -- the box and the query bound
  set M : V := N + vsum e with hM
  set Q : V := qb p M with hQ
  -- the table of `h` below `Q`, its bound `B` and β-parameters `c, d`
  obtain ⟨s, hs, hsv⟩ := table_exists h Q
  obtain ⟨c, d, hcd⟩ := beta_table s s (fun i _ => nth_le s i)
  have tab : ∀ y < Q, ((∃ z < s + 1, Entry c d y z ∧ T z) ↔ T' y) := by
    intro y hy
    rw [hT]
    have E := hcd y (hs ▸ hy)
    rw [hsv y hy] at E
    constructor
    · rintro ⟨z, -, hz, hTz⟩; rwa [entry_unique hz E] at hTz
    · intro hTy
      exact ⟨h y, lt_succ_iff_le.mpr (hsv y hy ▸ nth_le s y), E, hTy⟩
  -- the parameter list `e⃗, c, d, B, N` and the induction formula `x ≤ N → δ*`
  let e' : Fin (k+4) → V := Fin.append e ![c, d, s, N]
  let ψ : BFormula (k+4+1) :=
    bImp (.less (.var 0) (.succ (.var ⟨k+4, by omega⟩))) (star p)
  have get : ∀ j : ℕ, (hj : j < k) → nth (packV e') (j : V) = e ⟨j, hj⟩ := by
    intro j hj
    exact (packV_get e' (Fin.castAdd 4 ⟨j, hj⟩)).trans (Fin.append_left _ _ _)
  have g0 : nth (packV e') ((k : ℕ) : V) = c :=
    (packV_get e' (Fin.natAdd k ⟨0, by decide⟩)).trans (Fin.append_right _ _ _)
  have g1 : nth (packV e') ((k + 1 : ℕ) : V) = d :=
    (packV_get e' (Fin.natAdd k ⟨1, by decide⟩)).trans (Fin.append_right _ _ _)
  have g2 : nth (packV e') ((k + 2 : ℕ) : V) = s :=
    (packV_get e' (Fin.natAdd k ⟨2, by decide⟩)).trans (Fin.append_right _ _ _)
  have g3 : nth (packV e') ((k + 3 : ℕ) : V) = N :=
    (packV_get e' (Fin.natAdd k ⟨3, by decide⟩)).trans (Fin.append_right _ _ _)
  have agree : ∀ x, ∀ i : ℕ, i < k + 1 →
      nth (adjoin x (packV e')) (i : V) = nth (adjoin x (packV e)) (i : V) := by
    intro x i hi
    cases i with
    | zero => simp
    | succ j =>
      have hj : j < k := by omega
      rw [Nat.cast_succ, nth_adjoin_succ, nth_adjoin_succ, get j hj]
      exact (packV_get e ⟨j, hj⟩).symm
  -- the hypotheses of `star_iff` at `ρ = (x, e⃗, c, d, B, N)` with `x ≤ N`
  have hyp : ∀ x, x ≤ N → EnvLe (k+1) (adjoin x (packV e')) M ∧
      nth (adjoin x (packV e')) ((k + 1 : ℕ) : V) = c ∧
      nth (adjoin x (packV e')) ((k + 1 + 1 : ℕ) : V) = d ∧
      nth (adjoin x (packV e')) ((k + 1 + 2 : ℕ) : V) = s := by
    intro x hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simpa using le_trans hx le_self_add
      | succ j =>
        have hj : j < k := by omega
        rw [Nat.cast_succ, nth_adjoin_succ, get j hj]
        exact le_trans (le_vsum e _) le_add_self
    · rw [Nat.cast_succ, nth_adjoin_succ]; exact g0
    · rw [Nat.cast_succ (k+1), nth_adjoin_succ]; exact g1
    · show nth (adjoin x (packV e')) (((k + 2) + 1 : ℕ) : V) = s
      rw [Nat.cast_succ, nth_adjoin_succ]; exact g2
  have hN : ∀ x, nth (adjoin x (packV e')) ((k + 4 : ℕ) : V) = N := by
    intro x
    show nth (adjoin x (packV e')) (((k + 3) + 1 : ℕ) : V) = N
    rw [Nat.cast_succ, nth_adjoin_succ]; exact g3
  have keyψ : ∀ x, ψ.holdsRaw T (adjoin x (packV e')) ↔ (x ≤ N → p.holdsRaw T' (adjoin x (packV e))) := by
    intro x
    simp only [ψ, bImp, BFormula.holdsRaw, bval_var, bval_succ, Fin.val_zero, Nat.cast_zero,
      nth_adjoin_zero]
    rw [hN x, lt_succ_iff_le]
    constructor
    · intro H hx
      have Hs : (star p).holdsRaw T (adjoin x (packV e')) := by
        by_contra hn; exact H ⟨hx, hn⟩
      obtain ⟨h1, h2, h3, h4⟩ := hyp x hx
      rw [← holdsRaw_env_congr T' p (agree x)]
      exact (star_iff tab p M _ h1 le_rfl h2 h3 h4).mp Hs
    · rintro H ⟨hx, hn⟩
      apply hn
      obtain ⟨h1, h2, h3, h4⟩ := hyp x hx
      have Hp := (holdsRaw_env_congr T' p (agree x)).mpr (H hx)
      exact (star_iff tab p M _ h1 le_rfl h2 h3 h4).mpr Hp
  -- bounded induction for `T` applied to `ψ`
  have z0 : ψ.holdsRaw T (adjoin 0 (packV e')) := (keyψ 0).mpr fun _ => base
  have st : ∀ x, ψ.holdsRaw T (adjoin x (packV e')) → ψ.holdsRaw T (adjoin (x+1) (packV e')) := by
    intro x hx
    rw [keyψ] at hx ⊢
    intro hx1
    exact step x (hx (le_trans le_self_add hx1))
  exact (keyψ N).mp (ind (k+4) ψ e' z0 st N) le_rfl

end PropSnd.Witness
