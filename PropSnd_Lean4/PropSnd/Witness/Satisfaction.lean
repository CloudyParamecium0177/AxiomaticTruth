import PropSnd.Witness.Assignment
import PropSnd.Witness.GeneratorJ

/-!
# Round 6 (N8, model level): truth and satisfaction

Paper 3, Theorem `sat`, PA part, in the `¬,∧,∀` presentation of the project's codes
(decision D1). Everything is in an arbitrary model `V` of PA, for every internal formula
code (every number decodes as a formula) and every internal assignment.

**`CS⁻` (`CSClauses D`).** `D(φ, α)` is a binary predicate on `V`. It is false unless `α` is
an assignment with domain exactly `FV(φ)`, coded canonically (`Legal φ α`:
`len α = len (fvl φ)`). At an equation the values of the two sides under `α` are compared
(`tvalE`); at a negation `α` is kept; at a conjunction `α` is restricted to the free
variables of each conjunct; at `∀v θ` the value `a` is assigned to `v` and the extended
assignment is restricted to `FV(θ)`, for all `a`. There is no side condition on `v`, so
vacuous binders are included; the clauses govern every internal formula.

**From truth to satisfaction** (`Dof_clauses`). For a predicate `T` with the numeral
clauses (`WClauses Wnum T`), `D_T(φ, α) = Legal(φ, α) ∧ T(c(φ, α))` satisfies `CS⁻`
(paper: "Use `P_num(c(φ, α))` as satisfaction, and put it false on illegal pairs"). The
proof uses only the closing identities of `Witness.Assignment` and one truth clause per
case; no REG, no induction involving `T`.

**From satisfaction to truth.** For `D` with `CS⁻`:
* `Dx D φ env = D(φ, env ↾ FV(φ))` is satisfaction under an arbitrary environment; it
  obeys the Tarski clauses `Dx_eqn`, `Dx_neg`, `Dx_and`, `Dx_allQ` (derived from `CS⁻` at
  one node each) and depends only on the free variables (`Dx_congr`).
* `sat_qf`: disquotation of each fixed standard arithmetic formula under `D` (external
  induction on the fixed formula, as round 5's `truth_qf`).
* `Hl D J λ a = D(F_λ(x), [x ↦ a])` with the round-5/6 generator `F` (`genJ`) and the
  canonical one-element assignment (`fvl F_λ = [x]`, `fvl_genJ`). `hl_iff_gx`: the
  conjunction and equality at the root force the value of `y` to be `a`; `dx_Uc`,
  `dx_Gall`, `dx_qE`: the child, quantifier and leaf conditions; `hl_leaf`, `hl_tNeg`,
  `hl_tAnd`, `hl_tAll`: the node conditions.
* `Psat D ω e = Sent(e) ∧ H_{sk e}(e)` satisfies `CT⁻_V` for the class `V` defined by `ω`
  (`Psat_wclauses`, `Psat_typing`), whenever `ω` defines closed terms.
There is no induction involving `D`: each step opens a fixed number of `CS⁻` clauses.
-/

namespace PropSnd.Witness
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Hilbert.Simul PropSnd.Hilbert.Tree
open Code

open private exists_succ_add_iff from PropSnd.Witness.FixedFormula

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-! ### The clauses of `CS⁻` -/

/-- The clauses of `CS⁻` for a binary predicate `D(φ, α)`, canonical assignments. -/
structure CSClauses (D : V → V → Prop) : Prop where
  legal : ∀ f α, D f α → Legal f α
  atom : ∀ a b α, Legal (eqn a b) α →
    (D (eqn a b) α ↔ tvalE (zipEnv (fvl (eqn a b)) α) a = tvalE (zipEnv (fvl (eqn a b)) α) b)
  neg : ∀ p α, Legal (Code.neg p) α → (D (Code.neg p) α ↔ ¬ D p α)
  and : ∀ p q α, Legal (Code.and p q) α →
    (D (Code.and p q) α ↔ D p (restr (zipEnv (fvl (Code.and p q)) α) (fvl p)) ∧
      D q (restr (zipEnv (fvl (Code.and p q)) α) (fvl q)))
  allQ : ∀ v p α, Legal (allQ v p) α →
    (D (allQ v p) α ↔ ∀ a, D p (restr (concat (zipEnv (fvl (allQ v p)) α) ⟪v, a⟫) (fvl p)))

/-! ### From numeral truth to satisfaction -/

/-- `D_T(φ, α) = Legal(φ, α) ∧ T(c(φ, α))`. -/
def Dof (T : V → Prop) (f α : V) : Prop := Legal f α ∧ T (close f α)

/-- **Truth to satisfaction**: numeral truth `T` gives a full `CS⁻` predicate. -/
theorem Dof_clauses {T : V → Prop} (cl : WClauses Wnum T) : CSClauses (Dof T) where
  legal := fun _ _ h => h.1
  atom := by
    intro a b α h
    obtain ⟨a', b', e, ca, cb, va, vb⟩ := close_eqn h
    unfold Dof; rw [e, cl.atom a' b' ca cb, va, vb]
    exact ⟨fun H => H.2, fun H => ⟨h, H⟩⟩
  neg := by
    intro p α h
    have hp : Legal p α := (legal_neg_iff p α).mp h
    unfold Dof; rw [close_neg, cl.neg _ (sent_close hp)]
    exact ⟨fun H H' => H.2 H'.2, fun H => ⟨h, fun H' => H ⟨hp, H'⟩⟩⟩
  and := by
    intro p q α h
    unfold Dof
    rw [close_and h, cl.and _ _ (sent_close (legal_restr _ _)) (sent_close (legal_restr _ _))]
    exact ⟨fun H => ⟨⟨legal_restr _ _, H.2.1⟩, ⟨legal_restr _ _, H.2.2⟩⟩, fun H => ⟨h, H.1.2, H.2.2⟩⟩
  allQ := by
    intro v p α h
    have hs : Sent (allQ v (simul (fvl (allQ v p)) (numList α) p)) := by
      rw [← close_allQ_eq]; exact sent_close h
    unfold Dof; rw [close_allQ_eq, cl.allQ _ _ hs]
    constructor
    · rintro ⟨-, H⟩ a
      exact ⟨legal_restr _ _, by rw [← close_allQ_inst h a]; exact H _ ⟨a, rfl⟩⟩
    · intro H
      refine ⟨h, fun t ⟨a, ht⟩ => ?_⟩
      rw [ht, close_allQ_inst h a]; exact (H a).2

/-! ### Satisfaction under an environment -/

/-- `D` at the restriction of the environment to `FV(φ)`. -/
def Dx (D : V → V → Prop) (f env : V) : Prop := D f (restr env (fvl f))

theorem Dx_congr (D : V → V → Prop) {f env env' : V}
    (h : ∀ w, FreeIn w f → lookupE env w = lookupE env' w) : Dx D f env ↔ Dx D f env' := by
  unfold Dx
  have : restr env (fvl f) = restr env' (fvl f) :=
    nth_ext (by simp) (fun j hj => by
      rw [len_restr] at hj
      rw [nth_restr hj, nth_restr hj, h _ (fvl_free hj)])
  rw [this]

private theorem lookup_zip_restr {xs env w : V} (hd : DistinctUpTo (len xs) xs)
    (hw : ∃ i < len xs, nth xs i = w) : lookupE (zipEnv xs (restr env xs)) w = lookupE env w := by
  obtain ⟨i, hi, rfl⟩ := hw
  rw [lookup_zip hd hi, nth_restr hi]

private theorem restr_zip_restr {xs env ys : V} (hd : DistinctUpTo (len xs) xs)
    (hsub : ∀ j < len ys, ∃ i < len xs, nth xs i = nth ys j) :
    restr (zipEnv xs (restr env xs)) ys = restr env ys :=
  nth_ext (by simp) (fun j hj => by
    rw [len_restr] at hj
    rw [nth_restr hj, nth_restr hj, lookup_zip_restr hd (hsub j hj)])

section clauses
variable {D : V → V → Prop} (cs : CSClauses D)
include cs

theorem Dx_eqn (a b env : V) : Dx D (eqn a b) env ↔ tvalE env a = tvalE env b := by
  unfold Dx
  rw [cs.atom a b _ (legal_restr _ _)]
  have hc : ∀ t, (∀ w, OccT w t → FreeIn w (eqn a b)) →
      tvalE (zipEnv (fvl (eqn a b)) (restr env (fvl (eqn a b)))) t = tvalE env t :=
    fun t ht => tvalE_congr _ _ t
      (fun w hw => lookup_zip_restr (fvl_distinct _) ((fvl_mem _ w).mpr (ht w hw)))
  rw [hc a (fun w hw => (freeIn_eqn_iff w a b).mpr (Or.inl hw)),
    hc b (fun w hw => (freeIn_eqn_iff w a b).mpr (Or.inr hw))]

theorem Dx_neg (p env : V) : Dx D (Code.neg p) env ↔ ¬ Dx D p env := by
  unfold Dx
  rw [fvl_neg, cs.neg p _ ((legal_neg_iff _ _).mpr (legal_restr _ _))]

theorem Dx_and (p q env : V) : Dx D (Code.and p q) env ↔ Dx D p env ∧ Dx D q env := by
  unfold Dx
  have ep := restr_zip_restr (env := env) (ys := fvl p) (fvl_distinct (Code.and p q))
    (fun j hj => (fvl_mem _ _).mpr ((freeIn_and_iff _ p q).mpr (Or.inl (fvl_free hj))))
  have eq := restr_zip_restr (env := env) (ys := fvl q) (fvl_distinct (Code.and p q))
    (fun j hj => (fvl_mem _ _).mpr ((freeIn_and_iff _ p q).mpr (Or.inr (fvl_free hj))))
  rw [cs.and p q _ (legal_restr _ _), ep, eq]

theorem Dx_allQ (v p env : V) : Dx D (allQ v p) env ↔ ∀ a, Dx D p (concat env ⟪v, a⟫) := by
  unfold Dx
  rw [cs.allQ v p _ (legal_restr _ _)]
  refine forall_congr' fun a => ?_
  have : restr (concat (zipEnv (fvl (allQ v p)) (restr env (fvl (allQ v p)))) ⟪v, a⟫) (fvl p) =
      restr (concat env ⟪v, a⟫) (fvl p) :=
    nth_ext (by simp) (fun j hj => by
      rw [len_restr] at hj
      rw [nth_restr hj, nth_restr hj, lookupE_concat, lookupE_concat]
      split_ifs with e
      · rfl
      · exact lookup_zip_restr (fvl_distinct _)
          ((fvl_mem _ _).mpr ((freeIn_allQ_iff _ v p).mpr ⟨Ne.symm e, fvl_free hj⟩)))
  rw [this]

theorem Dx_exQ (v p env : V) : Dx D (exQ v p) env ↔ ∃ a, Dx D p (concat env ⟪v, a⟫) := by
  unfold exQ
  rw [Dx_neg cs, Dx_allQ cs]
  simp only [Dx_neg cs, not_forall, not_not]

theorem Dx_imp (p q env : V) : Dx D (Code.imp p q) env ↔ (Dx D p env → Dx D q env) := by
  change Dx D (Code.neg (Code.and p (Code.neg q))) env ↔ _
  rw [Dx_neg cs, Dx_and cs, Dx_neg cs]; tauto

theorem Dx_or (p q env : V) : Dx D (Code.or p q) env ↔ (Dx D p env ∨ Dx D q env) := by
  change Dx D (Code.neg (Code.and (Code.neg p) (Code.neg q))) env ↔ _
  rw [Dx_neg cs, Dx_and cs, Dx_neg cs, Dx_neg cs]; tauto

end clauses

/-! ### Disquotation of fixed formulas under `D` -/

theorem tvalE_qt (env : V) (a : Fin n → V) : ∀ t : Semiterm ℒₒᵣ Empty n,
    tvalE env (qt a t) = Semiterm.valbm V (fun i => tvalE env (a i)) t
  | #i => by simp [qt]
  | &x => x.elim
  | .func .zero v => by simp [qt]; rfl
  | .func .one v => by simp [qt]; rfl
  | .func .add v => by simp [qt, tvalE_qt env a (v 0), tvalE_qt env a (v 1), Semiterm.val_func]; rfl
  | .func .mul v => by simp [qt, tvalE_qt env a (v 0), tvalE_qt env a (v 1), Semiterm.val_func]; rfl

/-- The slot codes do not see the binder names `b + m`, `m ≥ n`, of a quotation. -/
def SlotFresh (b n : ℕ) (a : Fin n → V) : Prop :=
  ∀ i, ∀ m : ℕ, n ≤ m → ∀ env c : V, tvalE (concat env ⟪(bname b m : V), c⟫) (a i) = tvalE env (a i)

private theorem slotFresh_cons {b n : ℕ} {a : Fin n → V} (h : SlotFresh b n a) :
    SlotFresh b (n + 1) (variableTerm (bname b n) :> a) := by
  intro i m hm env c
  cases i using Fin.cases with
  | zero =>
    simp only [Matrix.cons_val_zero, tvalE_var, lookupE_concat]
    rw [if_neg]
    intro e; have := bname_inj e; omega
  | succ j => simp only [Matrix.cons_val_succ]; exact h j m (by omega) env c

private theorem cons_tval {b n : ℕ} {a : Fin n → V} (h : SlotFresh b n a) (env c : V) :
    (fun i => tvalE (concat env ⟪(bname b n : V), c⟫) ((variableTerm (bname b n) :> a) i)) =
      (c :> fun i => tvalE env (a i)) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [lookupE_concat]
  | succ j => simp only [Matrix.cons_val_succ]; exact h j n le_rfl env c

private theorem tvalE_qt_fresh {b n : ℕ} {a : Fin n → V} (h : SlotFresh b n a) (env c : V)
    (t : Semiterm ℒₒᵣ Empty n) :
    tvalE (concat env ⟪(bname b n : V), c⟫) (qt a t) = tvalE env (qt a t) := by
  rw [tvalE_qt, tvalE_qt]
  congr 1; funext i; exact h i n le_rfl env c

section disquotation
variable {D : V → V → Prop} (cs : CSClauses D)
include cs

private theorem sat_rel_eq (b : ℕ) {n : ℕ} (a : Fin n → V) (env : V) (v : Fin 2 → Semiterm ℒₒᵣ Empty n) :
    Dx D (qf b a (.rel Language.ORing.Rel.eq v)) env ↔
      Semiformula.Evalbm V (fun i => tvalE env (a i)) (.rel Language.ORing.Rel.eq v) := by
  simp only [qf]
  rw [Dx_eqn cs, tvalE_qt, tvalE_qt]
  exact Iff.rfl

private theorem sat_rel_lt (b : ℕ) {n : ℕ} (a : Fin n → V) (ha : SlotFresh b n a) (env : V)
    (v : Fin 2 → Semiterm ℒₒᵣ Empty n) :
    Dx D (qf b a (.rel Language.ORing.Rel.lt v)) env ↔
      Semiformula.Evalbm V (fun i => tvalE env (a i)) (.rel Language.ORing.Rel.lt v) := by
  simp only [qf]
  rw [qlt, Dx_exQ cs]
  have e1 : (∃ c, Dx D (Code.eqn (Code.add (Code.succ (variableTerm (bname b n))) (qt a (v 0))) (qt a (v 1)))
      (concat env ⟪(bname b n : V), c⟫)) ↔ ∃ c : V, c + 1 + tvalE env (qt a (v 0)) = tvalE env (qt a (v 1)) := by
    refine exists_congr fun c => ?_
    rw [Dx_eqn cs, tvalE_add, tvalE_succ, tvalE_var, lookupE_concat, if_pos rfl,
      tvalE_qt_fresh ha, tvalE_qt_fresh ha]
  rw [e1, exists_succ_add_iff, tvalE_qt, tvalE_qt]
  exact Iff.rfl

/-- **Disquotation under satisfaction** of a fixed standard formula `φ`:
`Dx(φ(a), env) ↔ φ(a under env)`. External induction on `φ`. -/
theorem sat_qf (b : ℕ) : ∀ {n : ℕ} (φ : Semisentence ℒₒᵣ n) (a : Fin n → V) (_ : SlotFresh b n a) (env : V),
    Dx D (qf b a φ) env ↔ Semiformula.Evalbm V (fun i => tvalE env (a i)) φ
  | _, .verum, a, _, env => by
    change Dx D (Code.eqn 0 0) env ↔ Semiformula.Evalbm V _ ⊤
    simp only [LogicalConnective.HomClass.map_top, Prop.top_eq_true, iff_true]
    exact (Dx_eqn cs 0 0 env).mpr rfl
  | _, .falsum, a, _, env => by
    change Dx D (Code.neg (Code.eqn 0 0)) env ↔ Semiformula.Evalbm V _ ⊥
    simp only [LogicalConnective.HomClass.map_bot, Prop.bot_eq_false, iff_false]
    rw [Dx_neg cs]
    exact not_not.mpr ((Dx_eqn cs 0 0 env).mpr rfl)
  | _, .rel .eq v, a, _, env => sat_rel_eq cs b a env v
  | _, .rel .lt v, a, ha, env => sat_rel_lt cs b a ha env v
  | _, .nrel .eq v, a, _, env => by
    have ih := sat_rel_eq cs b a env v
    simp only [qf] at ih ⊢
    rw [Dx_neg cs, ih]
    exact Iff.rfl
  | _, .nrel .lt v, a, ha, env => by
    have ih := sat_rel_lt cs b a ha env v
    simp only [qf] at ih ⊢
    rw [Dx_neg cs, ih]
    exact Iff.rfl
  | _, .and φ ψ, a, ha, env => by
    have ih1 := sat_qf b φ a ha env
    have ih2 := sat_qf b ψ a ha env
    change Dx D (Code.and (qf b a φ) (qf b a ψ)) env ↔ Semiformula.Evalbm V _ (φ ⋏ ψ)
    rw [Dx_and cs, ih1, ih2]
    simp
  | _, .or φ ψ, a, ha, env => by
    have ih1 := sat_qf b φ a ha env
    have ih2 := sat_qf b ψ a ha env
    change Dx D (Code.or (qf b a φ) (qf b a ψ)) env ↔ Semiformula.Evalbm V _ (φ ⋎ ψ)
    rw [Dx_or cs, ih1, ih2]
    simp
  | n, .all φ, a, ha, env => by
    change Dx D (Code.allQ (bname b n) (qf b (variableTerm (bname b n) :> a) φ)) env ↔
      Semiformula.Evalbm V _ (∀' φ)
    rw [Dx_allQ cs, Semiformula.eval_all]
    refine forall_congr' fun c => ?_
    rw [sat_qf b φ _ (slotFresh_cons ha) _, cons_tval ha]
  | n, .ex φ, a, ha, env => by
    change Dx D (Code.exQ (bname b n) (qf b (variableTerm (bname b n) :> a) φ)) env ↔
      Semiformula.Evalbm V _ (∃' φ)
    rw [Dx_exQ cs, Semiformula.eval_ex]
    refine exists_congr fun c => ?_
    rw [sat_qf b φ _ (slotFresh_cons ha) _, cons_tval ha]

end disquotation

/-! ### The generator under satisfaction -/

private theorem n01 : (0 : V) ≠ 1 := by exact_mod_cast (by decide : (0:ℕ) ≠ 1)
private theorem n02 : (0 : V) ≠ 2 := by exact_mod_cast (by decide : (0:ℕ) ≠ 2)
private theorem n12 : (1 : V) ≠ 2 := by exact_mod_cast (by decide : (1:ℕ) ≠ 2)

private theorem bb_ne (k : ℕ) (hk : k < 3) (m : ℕ) : (bname bb m : V) ≠ ((k : ℕ) : V) := by
  intro e
  have e' : 3 + m = k := by exact_mod_cast (show ((3 + m : ℕ) : V) = ((k : ℕ) : V) from e)
  omega

private theorem fresh_var (k : ℕ) (hk : k < 3) (m : ℕ) (env c : V) :
    tvalE (concat env ⟪(bname bb m : V), c⟫) (variableTerm ((k : ℕ) : V)) = tvalE env (variableTerm ((k : ℕ) : V)) := by
  rw [tvalE_var, tvalE_var, lookupE_concat, if_neg (bb_ne k hk m)]

private theorem slotFresh_YX : SlotFresh bb 2 (slotYX : Fin 2 → V) := by
  intro i m _ env c
  cases i using Fin.cases with
  | zero => simpa [slotYX] using fresh_var (V := V) 1 (by decide) m env c
  | succ j => cases j using Fin.cases with
    | zero => simpa [slotYX] using fresh_var (V := V) 0 (by decide) m env c
    | succ k => exact k.elim0

private theorem slotFresh_YWX : SlotFresh bb 3 (slotYWX : Fin 3 → V) := by
  intro i m _ env c
  cases i using Fin.cases with
  | zero => simpa [slotYWX] using fresh_var (V := V) 1 (by decide) m env c
  | succ j => cases j using Fin.cases with
    | zero => simpa [slotYWX] using fresh_var (V := V) 2 (by decide) m env c
    | succ k => cases k using Fin.cases with
      | zero => simpa [slotYWX] using fresh_var (V := V) 0 (by decide) m env c
      | succ l => exact l.elim0

private theorem slotFresh_Y : SlotFresh bb 1 (slotY : Fin 1 → V) := by
  intro i m _ env c
  cases i using Fin.cases with
  | zero => simpa [slotY] using fresh_var (V := V) 1 (by decide) m env c
  | succ k => exact k.elim0

private theorem tv_slotYX (env : V) :
    (fun i => tvalE env ((slotYX : Fin 2 → V) i)) = ![lookupE env 1, lookupE env 0] := by
  funext i
  cases i using Fin.cases with
  | zero => simp [slotYX]
  | succ j => cases j using Fin.cases with
    | zero => simp [slotYX]
    | succ k => exact k.elim0

private theorem tv_slotYWX (env : V) :
    (fun i => tvalE env ((slotYWX : Fin 3 → V) i)) = ![lookupE env 1, lookupE env 2, lookupE env 0] := by
  funext i
  cases i using Fin.cases with
  | zero => simp [slotYWX]
  | succ j => cases j using Fin.cases with
    | zero => simp [slotYWX]
    | succ k => cases k using Fin.cases with
      | zero => simp [slotYWX]
      | succ l => exact l.elim0

private theorem tv_slotY (env : V) : (fun i => tvalE env ((slotY : Fin 1 → V) i)) = ![lookupE env 1] := by
  funext i
  cases i using Fin.cases with
  | zero => simp [slotY]
  | succ k => exact k.elim0

/-- A formula with exactly one free variable `x` has the free-variable list `[x]`. -/
theorem fvl_single {f x : V} (h : ∀ w, FreeIn w f ↔ w = x) : fvl f = concat 0 x := by
  have mem : ∀ w, (∃ i < len (fvl f), nth (fvl f) i = w) ↔ w = x := fun w => (fvl_mem f w).trans (h w)
  obtain ⟨i0, hi0, -⟩ := (mem x).mpr rfl
  have pos : 0 < len (fvl f) := lt_of_le_of_lt (zero_le _) hi0
  have len1 : len (fvl f) = 1 := by
    rcases lt_or_eq_of_le (pos_iff_one_le.mp pos) with h1 | h1
    · have a0 := (mem (nth (fvl f) 0)).mp ⟨0, pos, rfl⟩
      have a1 := (mem (nth (fvl f) 1)).mp ⟨1, h1, rfl⟩
      exact absurd (a0.trans a1.symm) (ne_of_lt (fvl_strict f 0 pos 1 h1 _root_.zero_lt_one))
    · exact h1.symm
  refine nth_ext (by rw [len1, len_concat, len_nil, zero_add]) (fun i hi => ?_)
  rw [len1, lt_one_iff_eq_zero] at hi
  subst hi
  rw [concat_nth_len' _ _ len_nil]
  exact (mem _).mp ⟨0, pos, rfl⟩

section generator
variable (J : Semisentence ℒₒᵣ 3)

theorem freeIn_genJ_iff (l w : V) : FreeIn w (genJ J l) ↔ w = 0 := by
  constructor
  · intro h
    by_contra hw
    obtain ⟨r, hr⟩ := h
    exact hr (free_genJ J l w r hw)
  · rintro rfl
    refine ⟨0, fun e => ?_⟩
    rw [genJ_inst] at e
    have e2 : genJ J l = exQ 1 (Code.and (eqn (variableTerm 1) (variableTerm 0)) (genGJ J l)) := by
      rw [genJ_eq]; rfl
    rw [e2] at e
    unfold exQ at e
    have := (eqn_inj (and_inj (neg_inj (allQ_inj (neg_inj e)).2)).1).2
    exact variableTerm_ne_zero 0 this.symm

theorem fvl_genJ (l : V) : fvl (genJ J l) = concat 0 0 := fvl_single (freeIn_genJ_iff J l)

private theorem free_genGJ_only {l w : V} (h : FreeIn w (genGJ J l)) : w = 1 := by
  by_contra hw
  obtain ⟨r, hr⟩ := h
  exact hr (free_genGJ J l w r hw)

/-- `H_λ(a) = D(F_λ(x), [x ↦ a])`: the canonical one-element assignment. -/
def Hl (D : V → V → Prop) (l a : V) : Prop := D (genJ J l) (concat 0 a)

/-- `G_λ(y)` under `[y ↦ b]`. -/
def Gx (D : V → V → Prop) (l b : V) : Prop := Dx D (genGJ J l) (concat 0 ⟪1, b⟫)

theorem hl_iff_dx (D : V → V → Prop) (l a : V) : Hl J D l a ↔ Dx D (genJ J l) (concat 0 ⟪0, a⟫) := by
  unfold Hl Dx
  have : restr (concat 0 ⟪0, a⟫) (fvl (genJ J l)) = concat 0 a := by
    rw [fvl_genJ]
    refine nth_ext (by simp) (fun i hi => ?_)
    rw [len_restr, len_concat, len_nil, zero_add, lt_one_iff_eq_zero] at hi
    subst hi
    rw [nth_restr (by simp), concat_nth_len' _ _ len_nil, concat_nth_len' _ _ len_nil, lookupE_concat,
      if_pos rfl]
  rw [this]

/-- `F_λ` is free only in `x`: its satisfaction depends only on the value of `x`. -/
theorem dx_genJ_congr (D : V → V → Prop) (l env : V) :
    Dx D (genJ J l) env ↔ Hl J D l (lookupE env 0) := by
  rw [hl_iff_dx]
  refine Dx_congr D (fun w hw => ?_)
  rw [(freeIn_genJ_iff J l w).mp hw, lookupE_concat, if_pos rfl]

theorem dx_genGJ_congr (D : V → V → Prop) (l env : V) :
    Dx D (genGJ J l) env ↔ Gx J D l (lookupE env 1) := by
  unfold Gx
  refine Dx_congr D (fun w hw => ?_)
  rw [free_genGJ_only J hw, lookupE_concat, if_pos rfl]

section clauses
variable {D : V → V → Prop} (cs : CSClauses D)
include cs

/-- At the root of `F_λ`, the conjunction and equality force the value of `y` to be `a`:
`H_λ(a) ↔ D(G_λ(y), [y ↦ a])`. -/
theorem hl_iff_gx (l a : V) : Hl J D l a ↔ Gx J D l a := by
  rw [hl_iff_dx, genJ_eq]
  unfold Fw
  rw [Dx_exQ cs]
  simp only [Dx_and cs, Dx_eqn cs, tvalE_var, lookupE_concat, if_pos, if_neg n01.symm, lookupE_nil]
  constructor
  · rintro ⟨b, e, h⟩
    rw [dx_genGJ_congr, lookupE_concat, if_pos rfl] at h
    exact e ▸ h
  · intro h
    refine ⟨a, by simp, ?_⟩
    rw [dx_genGJ_congr, lookupE_concat, if_pos rfl]
    exact h

/-- The child condition `D(U_{L,κ}(y), env) ↔ ∃z (L(env(y), z) ∧ H_κ(z))`. -/
theorem dx_Uc (L : Semisentence ℒₒᵣ 2) (κ env : V) :
    Dx D (Uc (qf bb slotYX L) (genJ J κ)) env ↔
      ∃ z, Semiformula.Evalbm V ![lookupE env 1, z] L ∧ Hl J D κ z := by
  unfold Uc
  rw [Dx_exQ cs]
  refine exists_congr fun z => ?_
  rw [Dx_and cs, sat_qf cs bb L slotYX slotFresh_YX, tv_slotYX, dx_genJ_congr, lookupE_concat,
    lookupE_concat, if_pos rfl, if_neg n01]

/-- The quantifier node: `D(∀w∀x(J(y,w,x) → F_κ(x)), env) ↔ ∀ n z (J(env(y), n, z) → H_κ(z))`. -/
theorem dx_Gall (κ env : V) :
    Dx D (Gall (qJg J) (genJ J κ)) env ↔
      ∀ n z, Semiformula.Evalbm V ![lookupE env 1, n, z] J → Hl J D κ z := by
  unfold Gall
  rw [Dx_allQ cs]
  refine forall_congr' fun n => ?_
  rw [Dx_allQ cs]
  refine forall_congr' fun z => ?_
  rw [Dx_imp cs, qJg, sat_qf cs bb J slotYWX slotFresh_YWX, tv_slotYWX, dx_genJ_congr]
  simp only [lookupE_concat, if_pos, if_neg n01, if_neg n02, if_neg n12.symm, if_neg n02.symm]

theorem dx_qE (env : V) : Dx D qE env ↔ Semiformula.Evalbm V ![lookupE env 1] eqDef := by
  rw [qE, sat_qf cs bb eqDef slotY slotFresh_Y, tv_slotY]

/-! ### The node conditions -/

theorem hl_leaf (a : V) :
    Hl J D 0 a ↔ ∃ l r, a = eqn l r ∧ Code.ClosedTerm l ∧ Code.ClosedTerm r ∧ value l = value r := by
  rw [hl_iff_gx J cs]
  unfold Gx
  rw [genGJ_zero, dx_qE cs, lookupE_concat, if_pos rfl, eval_eqDef]

theorem hl_tNeg (κ a : V) : Hl J D (tNeg κ) a ↔ ¬ ∃ z, a = Code.neg z ∧ Hl J D κ z := by
  rw [hl_iff_gx J cs]
  unfold Gx
  change Dx D (genGJ J (Code.neg κ)) _ ↔ _
  rw [genGJ_neg, Dx_neg cs, qLNeg, dx_Uc J cs, lookupE_concat, if_pos rfl]
  simp only [eval_lNegDef]

theorem hl_tAnd (κ η a : V) :
    Hl J D (tAnd κ η) a ↔
      (∃ z, (∃ q, a = Code.and z q) ∧ Hl J D κ z) ∧ (∃ z, (∃ p, a = Code.and p z) ∧ Hl J D η z) := by
  rw [hl_iff_gx J cs]
  unfold Gx
  change Dx D (genGJ J (Code.and κ η)) _ ↔ _
  rw [genGJ_and, Dx_and cs, qLLeft, qLRight, dx_Uc J cs, dx_Uc J cs, lookupE_concat, if_pos rfl]
  simp only [eval_lLeftDef, eval_lRightDef]

theorem hl_tAll (κ a : V) :
    Hl J D (tAll κ) a ↔ ∀ n z, Semiformula.Evalbm V ![a, n, z] J → Hl J D κ z := by
  rw [hl_iff_gx J cs]
  unfold Gx
  rw [genGJ_tAll, dx_Gall J cs, lookupE_concat, if_pos rfl]

end clauses
end generator

/-! ### Satisfaction to truth -/

/-- `P(e) = Sent(e) ∧ H_{sk e}(e)`, with the generator for the target class `ω`. -/
def Psat (D : V → V → Prop) (ω : Semisentence ℒₒᵣ 1) (e : V) : Prop := Sent e ∧ Hl (jDef ω) D (sk e) e

section psat
variable {D : V → V → Prop} (cs : CSClauses D) (ω : Semisentence ℒₒᵣ 1)
include cs

omit cs in
theorem Psat_typing : Typing (Psat D ω) := fun _ h => h.1

omit cs in
private theorem sent_eqn'' {l r : V} (hl : Code.ClosedTerm l) (hr : Code.ClosedTerm r) : Sent (eqn l r) := by
  intro x r'; rw [sub_eqn, hl x r', hr x r']

theorem Psat_atom (l r : V) (hl : Code.ClosedTerm l) (hr : Code.ClosedTerm r) :
    Psat D ω (eqn l r) ↔ value l = value r := by
  unfold Psat
  rw [sk_eqn, hl_leaf _ cs]
  constructor
  · rintro ⟨_, l', r', e, -, -, hv⟩
    obtain ⟨rfl, rfl⟩ := eqn_inj e
    exact hv
  · intro hv
    exact ⟨sent_eqn'' hl hr, l, r, rfl, hl, hr, hv⟩

theorem Psat_neg (f : V) (hf : Sent f) : Psat D ω (Code.neg f) ↔ ¬ Psat D ω f := by
  unfold Psat
  rw [sk_neg, hl_tNeg _ cs]
  constructor
  · rintro ⟨_, h⟩ ⟨_, h'⟩; exact h ⟨f, rfl, h'⟩
  · intro h
    refine ⟨sentNeg f hf, ?_⟩
    rintro ⟨z, e, hz⟩
    rw [← neg_inj e] at hz
    exact h ⟨hf, hz⟩

theorem Psat_and (f g : V) (hf : Sent f) (hg : Sent g) :
    Psat D ω (Code.and f g) ↔ Psat D ω f ∧ Psat D ω g := by
  unfold Psat
  rw [sk_and, hl_tAnd _ cs]
  constructor
  · rintro ⟨_, ⟨z, ⟨q, e⟩, hz⟩, ⟨z', ⟨p, e'⟩, hz'⟩⟩
    rw [← (and_inj e).1] at hz
    rw [← (and_inj e').2] at hz'
    exact ⟨⟨hf, hz⟩, ⟨hg, hz'⟩⟩
  · rintro ⟨⟨_, h⟩, ⟨_, h'⟩⟩
    exact ⟨sentAnd f g hf hg, ⟨f, ⟨g, rfl⟩, h⟩, ⟨g, ⟨f, rfl⟩, h'⟩⟩

theorem Psat_allQ (hV : ∀ n : V, Wof ω n → Code.ClosedTerm n) (v f : V) (h : Sent (Code.allQ v f)) :
    Psat D ω (Code.allQ v f) ↔ ∀ t, Wof ω t → Psat D ω (replace v t f) := by
  unfold Psat
  rw [sk_allQ, hl_tAll _ cs]
  simp only [eval_jDef]
  constructor
  · rintro ⟨_, H⟩ t ht
    refine ⟨Subst.sentInstanceTerm h (hV t ht), ?_⟩
    rw [sk_replace]
    exact H t _ ⟨v, f, rfl, ht, rfl⟩
  · intro H
    refine ⟨h, ?_⟩
    rintro n z ⟨v', p', e, hn, rfl⟩
    obtain ⟨rfl, rfl⟩ := allQ_inj e
    have := (H n hn).2
    rwa [sk_replace] at this

/-- **Satisfaction to truth**: `P` satisfies the clauses `CT⁻_V` for the class defined by `ω`
(vacuous quantification included); typing is `Psat_typing`. -/
theorem Psat_wclauses (hV : ∀ n : V, Wof ω n → Code.ClosedTerm n) : WClauses (Wof ω) (Psat D ω) :=
  { atom := Psat_atom cs ω
    neg := Psat_neg cs ω
    and := Psat_and cs ω
    allQ := Psat_allQ cs ω hV }

end psat

end PropSnd.Witness
