import PropSnd.Hilbert.Beta

/-!
# Round 2 (G2): the reverse implication by bounded truth induction on proof lines

Core proof §3 and full paper Proposition 3.2 (`proof-induction`): over PA with the
Boolean truth clauses, `IΔ₀(T)` implies `PropRef`, hence `Snd`.

The proof is the paper's. Fix an internal Hilbert proof `p` with `m = lh(p) > 0`
lines, all true premises allowed. Choose the bound `B = p` (every line code is at
most `p`) and a β-table `c, d` for the lines (`beta_table`). Apply bounded truth
induction to the fixed standard bounded formula

    Θ(k) ≡ ∀ i<k (i<m → ∀ e≤B (Entry(c,d,i,e) → T(e))),

written `thetaB` below, with the parameters `c, d, m, B`. The step reads each
proof line through `Entry`. An axiom line is true by the Boolean pattern of its
scheme (`axiom_true`), a premise line by hypothesis, and a modus ponens line by
the Boolean clauses and two earlier lines. No truth value of a proof line is
coded, and no PA induction is applied to a formula with `T`.

The truth atoms of `thetaB` are *raw*: `BFormula.holdsRaw P` reads `truth t` as
`P(t)`. The two cases of the paper are separate corollaries:

* raw truth atoms, `P = T` (`propRefH_of_induction`); typing is not needed;
* without typing, `P = T_s = Sent ∧ T` (`propRefH_of_Ts`); the original
  `BFormula.holds T` is `holdsRaw (Ts T)` (`holds_iff_holdsRaw`).

Only the Θ-instances of the induction scheme are assumed (`ThetaInduction`), with
standard-length parameter lists `(c,d,m,B)`; the object theory supplies them as
instances of its induction axioms.
-/

namespace PropSnd.Hilbert
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open Code

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-! ### Bounded formulas with raw truth atoms -/

/-- The bounded formulas of `PropSnd.Arithmetic.BFormula`, with the truth atom read
as `P(t)` for an arbitrary predicate `P`. -/
def _root_.PropSnd.Arithmetic.BFormula.holdsRaw (P : V → Prop) : BFormula k → V → Prop
  | .eqt t u, e => t.val e = u.val e
  | .less t u, e => t.val e < u.val e
  | .truth t, e => P (t.val e)
  | .neg p, e => ¬p.holdsRaw P e
  | .conj p q, e => p.holdsRaw P e ∧ q.holdsRaw P e
  | .exLt t p, e => ∃ i < t.val e, p.holdsRaw P (adjoin i e)

/-- The original reading of truth atoms is the raw reading for `T_s`. -/
theorem holds_iff_holdsRaw (T : V → Prop) (φ : BFormula k) (e : V) :
    φ.holds T e ↔ φ.holdsRaw (Ts T) e := by
  induction φ generalizing e with
  | eqt t u => exact Iff.rfl
  | less t u => exact Iff.rfl
  | truth t => exact Iff.rfl
  | neg p ih => exact (ih e).not
  | conj p q ip iq => exact and_congr (ip e) (iq e)
  | exLt t p ih => exact exists_congr fun i => and_congr_right fun _ => ih _

/-- Pointwise equivalent predicates give equivalent readings. -/
theorem holdsRaw_congr {P Q : V → Prop} (h : ∀ x, P x ↔ Q x) (φ : BFormula k) (e : V) :
    φ.holdsRaw P e ↔ φ.holdsRaw Q e := by
  induction φ generalizing e with
  | eqt t u => exact Iff.rfl
  | less t u => exact Iff.rfl
  | truth t => exact h _
  | neg p ih => exact (ih e).not
  | conj p q ip iq => exact and_congr (ip e) (iq e)
  | exLt t p ih => exact exists_congr fun i => and_congr_right fun _ => ih _

/-! ### The formula Θ -/

/-- Implication `p → q` as `¬(p ∧ ¬q)`. -/
def bImp (p q : BFormula k) : BFormula k := .neg (.conj p (.neg q))
/-- Bounded universal quantification `∀ x < t, p` as `¬∃ x < t, ¬p`. -/
def bAllLt (t : BTerm k) (p : BFormula (k+1)) : BFormula k := .neg (.exLt t (.neg p))

/-- `Entry(c,d,i,e)` in the de Bruijn context `[e, i, k, c, d, m, B]`:
`e < (i+1)d+1 ∧ ∃ q < c+1, c = q((i+1)d+1) + e`. -/
def entryB : BFormula 7 :=
  .conj (.less (.var 0) (.succ (.mul (.succ (.var 1)) (.var 4))))
    (.exLt (.succ (.var 3))
      (.eqt (.var 4) (.add (.mul (.var 0) (.succ (.mul (.succ (.var 2)) (.var 5)))) (.var 1))))

/-- `Θ(k) ≡ ∀ i<k (i<m → ∀ e<B+1 (Entry(c,d,i,e) → T(e)))`, with the induction
variable `k` first and the parameters `c, d, m, B` after it. -/
def thetaB : BFormula 5 :=
  bAllLt (.var 0)
    (bImp (.less (.var 0) (.var 4))
      (bAllLt (.succ (.var 5))
        (bImp entryB (.truth (.var 0)))))

/-- The parameter vector `(c, d, m, B)`. -/
noncomputable def thetaParams (c d m B : V) : V := adjoin c (adjoin d (adjoin m (adjoin B 0)))

@[simp] theorem nth_adjoin_ofNat (x v : V) (n : ℕ) [n.AtLeastTwo] :
    nth (adjoin x v) (no_index (OfNat.ofNat n : V)) = nth v ((OfNat.ofNat n - 1 : ℕ) : V) := by
  have two : 2 ≤ n := Nat.AtLeastTwo.prop
  have h : (OfNat.ofNat n : V) = ((OfNat.ofNat n - 1 : ℕ) : V) + 1 := by
    calc (OfNat.ofNat n : V) = ((OfNat.ofNat n : ℕ) : V) := (Nat.cast_ofNat).symm
      _ = (((OfNat.ofNat n - 1 : ℕ) + 1 : ℕ) : V) := by congr 1; change n = n - 1 + 1; omega
      _ = ((OfNat.ofNat n - 1 : ℕ) : V) + 1 := Nat.cast_succ _
  rw [h, nth_adjoin_succ]

/-- The reading of `Θ`. -/
theorem thetaB_holds (P : V → Prop) (c d m B k : V) :
    thetaB.holdsRaw P (adjoin k (thetaParams c d m B)) ↔
      ∀ i < k, i < m → ∀ e < B+1, Entry c d i e → P e := by
  simp [thetaB, bAllLt, bImp, entryB, BFormula.holdsRaw, BTerm.val, BTerm.compile, thetaParams,
    Entry, lt_succ_iff_le]

/-- The instances of the bounded induction scheme for `Θ`, truth atoms read by `P`. -/
def ThetaInduction (P : V → Prop) : Prop :=
  ∀ c d m B : V, thetaB.holdsRaw P (adjoin 0 (thetaParams c d m B)) →
    (∀ k, thetaB.holdsRaw P (adjoin k (thetaParams c d m B)) →
      thetaB.holdsRaw P (adjoin (k+1) (thetaParams c d m B))) →
    ∀ k, thetaB.holdsRaw P (adjoin k (thetaParams c d m B))

theorem ThetaInduction.congr {P Q : V → Prop} (h : ∀ x, P x ↔ Q x) (ind : ThetaInduction P) :
    ThetaInduction Q := by
  intro c d m B z s k
  rw [← holdsRaw_congr h] at z ⊢
  exact ind c d m B z (fun k hk => (holdsRaw_congr h _ _).mpr (s k ((holdsRaw_congr h _ _).mp hk))) k

/-! ### Truth of axiom instances and of modus ponens -/

/-- The Boolean truth clauses on legal sentence codes. -/
structure BooleanClauses (P : V → Prop) : Prop where
  neg : ∀ f, Sent f → (P (Code.neg f) ↔ ¬ P f)
  and : ∀ f g, Sent f → Sent g → (P (Code.and f g) ↔ P f ∧ P g)

theorem Clauses.boolean {T : V → Prop} (cl : Clauses T) : BooleanClauses T := ⟨cl.neg, cl.and⟩

theorem BooleanClauses.ts {T : V → Prop} (bc : BooleanClauses T) : BooleanClauses (Ts T) := by
  refine ⟨fun f hf => ?_, fun f g hf hg => ?_⟩
  · simp only [Ts, hf, true_and, sentNeg _ hf, bc.neg f hf]
  · simp only [Ts, hf, hg, true_and, sentAnd _ _ hf hg, bc.and f g hf hg]

open Classical in
/-- A legal instance of a pattern is true exactly when the pattern evaluates to
`true` under the truth values of its parameters. Parameters that do not occur in
the pattern are unconstrained. -/
theorem pattern_truth {P : V → Prop} (bc : BooleanClauses P) (s : Scheme) (r : Fin 4 → V)
    (h : Sent (s.inst Code.conn r)) :
    P (s.inst Code.conn r) ↔ s.val (fun i => decide (P (r i))) = true := by
  induction s with
  | var i => simp [PropSnd.Sequent.Pattern.inst, PropSnd.Sequent.Pattern.val]
  | not p ih =>
    have hp : Sent (p.inst Code.conn r) := (sent_neg_iff _).mp h
    change P (Code.neg (p.inst Code.conn r)) ↔ (!(p.val _)) = true
    rw [bc.neg _ hp, ih hp]
    simp
  | and p q ihp ihq =>
    obtain ⟨hp, hq⟩ := (sent_and_iff _ _).mp h
    change P (Code.and (p.inst Code.conn r) (q.inst Code.conn r)) ↔ (p.val _ && q.val _) = true
    rw [bc.and _ _ hp hq, ihp hp, ihq hq]
    simp

open Classical in
/-- Every legal axiom instance is true: the fixed Boolean pattern of its scheme is a
tautology. -/
theorem axiom_true {P : V → Prop} (bc : BooleanClauses P) {a : V} (ha : IsAxiom a)
    (sa : Sent a) : P a := by
  obtain ⟨s, hs, t, rfl⟩ := ha
  rw [Scheme.prog_eval] at sa ⊢
  exact (pattern_truth bc s _ sa).mpr (Scheme.tautology hs _)

theorem BooleanClauses.impl {P : V → Prop} (bc : BooleanClauses P) {p q : V}
    (hp : Sent p) (hq : Sent q) : P (Code.imp p q) ↔ (P p → P q) := by
  change P (Code.neg (Code.and p (Code.neg q))) ↔ _
  rw [bc.neg _ (sentAnd _ _ hp (sentNeg _ hq)), bc.and _ _ hp (sentNeg _ hq), bc.neg _ hq]
  tauto

/-! ### PropRef from bounded induction -/

/-- Core proof §3, full paper Proposition 3.2, in every model of PA: the Boolean
clauses for `P` and the `Θ`-instances of bounded induction for `P` imply that every
sentence with an internal Hilbert proof from an internal list of `P`-true premises
is `P`-true. The premise list may be empty or nonstandard. -/
theorem propRef_of_thetaInduction {P : V → Prop} (bc : BooleanClauses P)
    (ind : ThetaInduction P) {Γ f : V} (prem : ∀ j < len Γ, P (nth Γ j)) (hf : HPr Γ f) :
    P f := by
  obtain ⟨p, valid, n, hlen, hlast⟩ := hf
  let m := len p
  let B := p
  have bound : ∀ i < len p, nth p i ≤ B := fun i _ => nth_le p i
  obtain ⟨c, d, table⟩ := beta_table p B bound
  -- Θ(m) gives the truth of every line.
  have all : ∀ k, thetaB.holdsRaw P (adjoin k (thetaParams c d m B)) := by
    apply ind c d m B
    · rw [thetaB_holds]; intro i hi; simp at hi
    · intro k hk
      rw [thetaB_holds] at hk ⊢
      intro i hi im e _ he
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with lt | rfl
      · exact hk i lt im e (lt_succ_iff_le.mpr ((entry_unique he (table i im)) ▸ bound i im)) he
      · -- the new line `i = k`, read through the table
        rw [entry_unique he (table i im)]
        have line : ∀ j < i, P (nth p j) := fun j hj =>
          hk j hj (lt_trans hj im) _ (lt_succ_iff_le.mpr (bound j (lt_trans hj im)))
            (table j (lt_trans hj im))
        obtain ⟨sent, just⟩ := valid i im
        rcases just with ax | ⟨j, hj, eq⟩ | ⟨j, hj, l, hl, eq⟩
        · exact axiom_true bc ax sent
        · exact eq ▸ prem j hj
        · have sl := (valid l (lt_trans hl im)).1
          rw [eq] at sl
          have tl := line l hl
          rw [eq] at tl
          exact (bc.impl ((sent_imp_iff _ _).mp sl).1 sent).mp tl (line j hj)
  have last := (thetaB_holds P c d m B (n+1)).mp (all (n+1)) n (by simp) (by simp [m, hlen])
    (nth p n) (lt_succ_iff_le.mpr (bound n (by simp [hlen]))) (table n (by simp [hlen]))
  exact hlast ▸ last

/-- The clauses and the `Θ`-instances of `IΔ₀(T)` (raw truth atoms) give `PropRef`
for `T`. Typing is not used. -/
theorem propRefH_of_induction {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T) :
    PropRefH T :=
  fun _ _ _ prem _ hf => propRef_of_thetaInduction cl.boolean ind prem hf

/-- Without typing, the clauses and the `Θ`-instances of `IΔ₀(T_s)` give
`PropRef` for `T` (and for `T_s`). -/
theorem propRefH_of_Ts {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction (Ts T)) :
    PropRefH T :=
  fun _ _ hΓ prem _ hf =>
    (propRef_of_thetaInduction cl.boolean.ts ind (fun j hj => ⟨hΓ j hj, prem j hj⟩) hf).2

end PropSnd.Hilbert
