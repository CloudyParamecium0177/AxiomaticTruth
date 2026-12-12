import PropSnd.Witness.Generator

/-!
# Round 5 (N4): the guard lemma and the one-node verification

Paper 2, proof of Proposition `witness-classes` ("The fixed outer form gives …" to "…
the literal identities supplied by the arithmetic recursion"); paper 3, Lemma `guard`
and displays (child), (quant) with the paragraph after them.

Model level, in an arbitrary model `V` of PA. The source predicate `T` is an arbitrary
predicate on `V` satisfying the clauses `CT⁻_W` of a witness class `W`
(`WClauses W T`, `WitnessClass W`); nothing else is assumed about it. The target class
is the class defined by a fixed formula `ω` (`Wof ω`). For every internal tree code `λ`:

* `Vl T ω λ a` is `V_λ(a) = T(F_λ(ā))` (paper 3) or `R_λ(a)` (paper 2);
* `Tnew T ω e` is `T'(e) = Sent(e) ∧ V_{sk e}(e)`, false off sentence codes.

**Results.**
* `truth_gen_open`, `guard` (Lemma 2): for closed `t`,
  `T(F_λ(t)) ↔ ∃ s ∈ W (s° = t° ∧ T(G_λ(s)))` and `T(F_λ(t)) ↔ V_λ(t°)`.
* `vl_of_node`: if `T(G_λ(r)) ↔ C(r°)` for all closed `r`, then `V_λ(a) ↔ C(a)`.
* `truth_child` (display (child)), `truth_quant` (display (quant), universal form of
  decision D2), and the node conditions `vl_leaf`, `vl_tNeg`, `vl_tAnd`, `vl_tAll`.
* `Tnew_typing`, `Tnew_atom`, `Tnew_neg`, `Tnew_and`, `Tnew_allQ`, and
  `Tnew_wclauses : WClauses (Wof ω) (Tnew T ω)`: `T'` satisfies `CT⁻_V`, typing
  included, vacuous quantification included.

**No induction involving `T`.** Every lemma below opens a fixed number of source
clauses at one node and applies `guard` at the children; the only inductions used are
the arithmetic ones of N3 (free variables, literal identities) and N1 (`sk_replace`),
which mention no truth predicate, and the external induction on the fixed graph
formulas in `truth_qf` (N2). The coverage hypothesis is used only for the source class
`W`; for the target class only closedness is needed.
-/

namespace PropSnd.Witness
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Hilbert.Tree
open Code

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- The class defined by a fixed formula `ω`. -/
def Wof (ω : Semisentence ℒₒᵣ 1) (n : V) : Prop := Semiformula.Evalbm V ![n] ω

/-- Typing `T(e) → Sent(e)`. -/
def Typing (T : V → Prop) : Prop := ∀ e, T e → Sent e

/-- `V_λ(a) = T(F_λ(ā))`. -/
def Vl (T : V → Prop) (ω : Semisentence ℒₒᵣ 1) (l a : V) : Prop := T (replace 0 (num a) (gen ω l))

/-- The new predicate `T'(e) = Sent(e) ∧ V_{sk(e)}(e)`. -/
def Tnew (T : V → Prop) (ω : Semisentence ℒₒᵣ 1) (e : V) : Prop := Sent e ∧ Vl T ω (sk e) e

/-! ### Small vectors of closed terms -/

private theorem closed2 {r s : V} (hr : Code.ClosedTerm r) (hs : Code.ClosedTerm s) :
    ∀ i, Code.ClosedTerm (![r, s] i) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using hr
  | succ j => cases j using Fin.cases with
    | zero => simpa using hs
    | succ k => exact k.elim0

private theorem closed3 {r s u : V} (hr : Code.ClosedTerm r) (hs : Code.ClosedTerm s) (hu : Code.ClosedTerm u) :
    ∀ i, Code.ClosedTerm (![r, s, u] i) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using hr
  | succ j => cases j using Fin.cases with
    | zero => simpa using hs
    | succ k => cases k using Fin.cases with
      | zero => simpa using hu
      | succ m => exact m.elim0

private theorem closed1 {r : V} (hr : Code.ClosedTerm r) : ∀ i, Code.ClosedTerm (![r] i) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using hr
  | succ k => exact k.elim0

private theorem value1 (r : V) : (fun i => value (![r] i)) = ![value r] := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ k => exact k.elim0

private theorem value2 (r s : V) : (fun i => value (![r, s] i)) = ![value r, value s] := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ j => cases j using Fin.cases with
    | zero => simp
    | succ k => exact k.elim0

private theorem value3 (r s u : V) : (fun i => value (![r, s, u] i)) = ![value r, value s, value u] := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ j => cases j using Fin.cases with
    | zero => simp
    | succ k => cases k using Fin.cases with
      | zero => simp
      | succ m => exact m.elim0

private theorem sent_eqn' {l r : V} (hl : Code.ClosedTerm l) (hr : Code.ClosedTerm r) : Sent (eqn l r) := by
  intro x s; simp [hl x s, hr x s]

private theorem zero_ne_one'' : (0 : V) ≠ 1 := by exact_mod_cast (by decide : (0:ℕ) ≠ 1)
private theorem two_ne_zero'' : (2 : V) ≠ 0 := by exact_mod_cast (by decide : (2:ℕ) ≠ 0)

/-- `∃x (L(r,x) ∧ F_κ(x))` is a sentence for closed `r`. -/
theorem sent_Uc {r : V} (hr : Code.ClosedTerm r) (L : Semisentence ℒₒᵣ 2) (κ : V) (ω : Semisentence ℒₒᵣ 1) :
    Sent (Uc (qf bb ![r, variableTerm 0] L) (gen ω κ)) := by
  intro x s
  rw [replace_Uc]
  split_ifs with e
  · rfl
  · have hx : x ≠ 0 := fun h => e h.symm
    rw [free_gen ω κ x s hx, replace_qf_fixed]
    intro i
    cases i using Fin.cases with
    | zero => simpa using hr x s
    | succ j => cases j using Fin.cases with
      | zero => simp [Ne.symm hx]
      | succ k => exact k.elim0

section verification
variable {W T : V → Prop} (wc : WitnessClass W) (cl : WClauses W T) (ω : Semisentence ℒₒᵣ 1)
include wc cl

/-! ### The guard lemma -/

/-- Opening the existential, conjunction and equality at the root of `F_λ(t)`. -/
theorem truth_gen_open (l : V) {t : V} (ht : Code.ClosedTerm t) :
    T (replace 0 t (gen ω l)) ↔ ∃ s, W s ∧ value s = value t ∧ T (replace 1 s (genG ω l)) := by
  have hs := sent_gen_inst ω l ht
  rw [gen_inst] at hs ⊢
  rw [cl.truth_exQ wc hs]
  apply exists_congr; intro s
  constructor
  · rintro ⟨hW, h⟩
    have cs := wc.closed s hW
    rw [Code.sub_and, Code.sub_eqn, Code.sub_variableTerm, if_pos rfl, ht 1 s,
      cl.and _ _ (sent_eqn' cs ht) (sent_genG_inst ω l cs), cl.atom _ _ cs ht] at h
    exact ⟨hW, h.1, h.2⟩
  · rintro ⟨hW, hv, h⟩
    have cs := wc.closed s hW
    refine ⟨hW, ?_⟩
    rw [Code.sub_and, Code.sub_eqn, Code.sub_variableTerm, if_pos rfl, ht 1 s,
      cl.and _ _ (sent_eqn' cs ht) (sent_genG_inst ω l cs), cl.atom _ _ cs ht]
    exact ⟨hv, h⟩

/-- **Lemma 2 (`guard`).** For every internal tree `λ` and closed term `t`,
`T(F_λ(t)) ↔ V_λ(t°)`. -/
theorem guard (l : V) {t : V} (ht : Code.ClosedTerm t) : T (replace 0 t (gen ω l)) ↔ Vl T ω l (value t) := by
  unfold Vl
  rw [truth_gen_open wc cl ω l ht, truth_gen_open wc cl ω l (num_closed _), val_num]

/-- A node condition depending on `r` only through `r°` transfers to `V_λ`. -/
theorem vl_of_node (l : V) (C : V → Prop)
    (hC : ∀ r, Code.ClosedTerm r → (T (replace 1 r (genG ω l)) ↔ C (value r))) (a : V) :
    Vl T ω l a ↔ C a := by
  unfold Vl
  rw [truth_gen_open wc cl ω l (num_closed a), val_num]
  constructor
  · rintro ⟨s, hW, hv, h⟩; rw [← hv]; exact (hC s (wc.closed s hW)).mp h
  · intro h
    obtain ⟨s, hW, rfl⟩ := wc.cover a
    exact ⟨s, hW, rfl, (hC s (wc.closed s hW)).mpr h⟩

/-! ### Displays (child) and (quant) -/

/-- **(child).** `T(U_{L,κ}(r)) ↔ ∃z (L(r°,z) ∧ V_κ(z))` for closed `r`. -/
theorem truth_child {r : V} (hr : Code.ClosedTerm r) (L : Semisentence ℒₒᵣ 2) (κ : V) :
    T (Uc (qf bb ![r, variableTerm 0] L) (gen ω κ)) ↔
      ∃ z, Semiformula.Evalbm V ![value r, z] L ∧ Vl T ω κ z := by
  have hs := sent_Uc hr L κ ω
  unfold Uc at hs ⊢
  rw [cl.truth_exQ wc hs]
  have key : ∀ s, W s → (T (replace 0 s (Code.and (qf bb ![r, variableTerm 0] L) (gen ω κ))) ↔
      Semiformula.Evalbm V ![value r, value s] L ∧ Vl T ω κ (value s)) := by
    intro s hW
    have cs := wc.closed s hW
    rw [Uc_body_inst hr, cl.and _ _ (sent_qf bb (closed2 hr cs) L) (sent_gen_inst ω κ cs),
      truth_qf wc cl bb L _ (closed2 hr cs), value2, guard wc cl ω κ cs]
  constructor
  · rintro ⟨s, hW, h⟩; exact ⟨_, (key s hW).mp h⟩
  · rintro ⟨z, h⟩
    obtain ⟨s, hW, rfl⟩ := wc.cover z
    exact ⟨s, hW, (key s hW).mpr h⟩

/-- **(quant)**, universal form (decision D2):
`T(G_{∀κ}(r)) ↔ ∀n ∀z (J(r°,n,z) → V_κ(z))` for closed `r`. -/
theorem truth_quant {r : V} (hr : Code.ClosedTerm r) (κ : V) :
    T (replace 1 r (genG ω (tAll κ))) ↔
      ∀ n z, Semiformula.Evalbm V ![value r, n, z] (jDef ω) → Vl T ω κ z := by
  have hs := sent_genG_inst ω (tAll κ) hr
  rw [genG_tAll_inst] at hs ⊢
  unfold Gall at hs ⊢
  rw [cl.allQ _ _ hs]
  -- one universal instance: the inner formula after substituting `s₁` for `w`
  have inner : ∀ s₁, W s₁ →
      (T (replace 2 s₁ (allQ 0 (imp (qf bb ![r, variableTerm 2, variableTerm 0] (jDef ω)) (gen ω κ)))) ↔
        ∀ z, Semiformula.Evalbm V ![value r, value s₁, z] (jDef ω) → Vl T ω κ z) := by
    intro s₁ hW₁
    have c₁ := wc.closed s₁ hW₁
    have hs₁ := Subst.sentInstanceTerm hs c₁
    rw [Gall_body_inst_w hr ω _ (free_gen ω κ 2 s₁ two_ne_zero'')] at hs₁ ⊢
    rw [cl.allQ _ _ hs₁]
    have key : ∀ s₂, W s₂ →
        (T (replace 0 s₂ (imp (qf bb ![r, s₁, variableTerm 0] (jDef ω)) (gen ω κ))) ↔
          (Semiformula.Evalbm V ![value r, value s₁, value s₂] (jDef ω) → Vl T ω κ (value s₂))) := by
      intro s₂ hW₂
      have c₂ := wc.closed s₂ hW₂
      rw [Gall_body_inst_x hr c₁, cl.toAtomBool.impl (sent_qf bb (closed3 hr c₁ c₂) _)
        (sent_gen_inst ω κ c₂), truth_qf wc cl bb _ _ (closed3 hr c₁ c₂), value3, guard wc cl ω κ c₂]
    constructor
    · intro h z
      obtain ⟨s₂, hW₂, rfl⟩ := wc.cover z
      exact (key s₂ hW₂).mp (h s₂ hW₂)
    · intro h s₂ hW₂
      exact (key s₂ hW₂).mpr (h _)
  constructor
  · intro h n
    obtain ⟨s₁, hW₁, rfl⟩ := wc.cover n
    exact (inner s₁ hW₁).mp (h s₁ hW₁)
  · intro h s₁ hW₁
    exact (inner s₁ hW₁).mpr (h _)

/-! ### The node conditions -/

theorem vl_leaf (a : V) :
    Vl T ω 0 a ↔ ∃ l r, a = eqn l r ∧ Code.ClosedTerm l ∧ Code.ClosedTerm r ∧ value l = value r := by
  refine vl_of_node wc cl ω 0
    (fun a => ∃ l r, a = eqn l r ∧ Code.ClosedTerm l ∧ Code.ClosedTerm r ∧ value l = value r)
    (fun r hr => ?_) a
  rw [genG_zero, qE, replace_qf_y, slotY_inst, truth_qf wc cl bb eqDef _ (closed1 hr), value1,
    eval_eqDef]

theorem vl_tNeg (κ a : V) : Vl T ω (tNeg κ) a ↔ ¬ ∃ z, a = Code.neg z ∧ Vl T ω κ z := by
  refine vl_of_node wc cl ω (tNeg κ) (fun a => ¬ ∃ z, a = Code.neg z ∧ Vl T ω κ z) (fun r hr => ?_) a
  change T (replace 1 r (genG ω (Code.neg κ))) ↔ _
  rw [genG_neg_inst, cl.neg _ (sent_Uc hr lNegDef κ ω), truth_child wc cl ω hr]
  simp only [eval_lNegDef]

theorem vl_tAnd (κ η a : V) :
    Vl T ω (tAnd κ η) a ↔
      (∃ z, (∃ q, a = Code.and z q) ∧ Vl T ω κ z) ∧ (∃ z, (∃ p, a = Code.and p z) ∧ Vl T ω η z) := by
  refine vl_of_node wc cl ω (tAnd κ η)
    (fun a => (∃ z, (∃ q, a = Code.and z q) ∧ Vl T ω κ z) ∧ (∃ z, (∃ p, a = Code.and p z) ∧ Vl T ω η z))
    (fun r hr => ?_) a
  change T (replace 1 r (genG ω (Code.and κ η))) ↔ _
  rw [genG_and_inst, cl.and _ _ (sent_Uc hr lLeftDef κ ω) (sent_Uc hr lRightDef η ω),
    truth_child wc cl ω hr, truth_child wc cl ω hr]
  simp only [eval_lLeftDef, eval_lRightDef]

theorem vl_tAll (κ a : V) :
    Vl T ω (tAll κ) a ↔ ∀ n z, (∃ v p, a = Code.allQ v p ∧ Wof ω n ∧ z = replace v n p) → Vl T ω κ z := by
  refine vl_of_node wc cl ω (tAll κ)
    (fun a => ∀ n z, (∃ v p, a = Code.allQ v p ∧ Wof ω n ∧ z = replace v n p) → Vl T ω κ z)
    (fun r hr => ?_) a
  rw [truth_quant wc cl ω hr]
  simp only [eval_jDef, Wof]

/-! ### `T'` satisfies `CT⁻_V` -/

omit wc cl in
theorem Tnew_typing : Typing (Tnew T ω) := fun _ h => h.1

theorem Tnew_atom (l r : V) (hl : Code.ClosedTerm l) (hr : Code.ClosedTerm r) :
    Tnew T ω (eqn l r) ↔ value l = value r := by
  unfold Tnew
  rw [sk_eqn, vl_leaf wc cl ω]
  constructor
  · rintro ⟨_, l', r', e, -, -, hv⟩
    obtain ⟨rfl, rfl⟩ := eqn_inj e
    exact hv
  · intro hv
    exact ⟨sent_eqn' hl hr, l, r, rfl, hl, hr, hv⟩

theorem Tnew_neg (f : V) (hf : Sent f) : Tnew T ω (Code.neg f) ↔ ¬ Tnew T ω f := by
  unfold Tnew
  rw [sk_neg, vl_tNeg wc cl ω]
  constructor
  · rintro ⟨_, h⟩ ⟨_, h'⟩; exact h ⟨f, rfl, h'⟩
  · intro h
    refine ⟨sentNeg f hf, ?_⟩
    rintro ⟨z, e, hz⟩
    rw [← neg_inj e] at hz
    exact h ⟨hf, hz⟩

theorem Tnew_and (f g : V) (hf : Sent f) (hg : Sent g) :
    Tnew T ω (Code.and f g) ↔ Tnew T ω f ∧ Tnew T ω g := by
  unfold Tnew
  rw [sk_and, vl_tAnd wc cl ω]
  constructor
  · rintro ⟨_, ⟨z, ⟨q, e⟩, hz⟩, ⟨z', ⟨p, e'⟩, hz'⟩⟩
    rw [← (and_inj e).1] at hz
    rw [← (and_inj e').2] at hz'
    exact ⟨⟨hf, hz⟩, ⟨hg, hz'⟩⟩
  · rintro ⟨⟨_, h⟩, ⟨_, h'⟩⟩
    exact ⟨sentAnd f g hf hg, ⟨f, ⟨g, rfl⟩, h⟩, ⟨g, ⟨f, rfl⟩, h'⟩⟩

/-- The `∀` clause for the target class: `T'(∀v θ) ↔ ∀t ∈ V T'(θ[t/v])`, for every
sentence `∀v θ` (vacuous binders included). Only closedness of the target class is used. -/
theorem Tnew_allQ (hV : ∀ n : V, Wof ω n → Code.ClosedTerm n) (v f : V) (h : Sent (Code.allQ v f)) :
    Tnew T ω (Code.allQ v f) ↔ ∀ t, Wof ω t → Tnew T ω (replace v t f) := by
  unfold Tnew
  rw [sk_allQ, vl_tAll wc cl ω]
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

/-- **`T'` satisfies `CT⁻_V`** (the clauses; typing is `Tnew_typing`). -/
theorem Tnew_wclauses (hV : ∀ n : V, Wof ω n → Code.ClosedTerm n) : WClauses (Wof ω) (Tnew T ω) :=
  { atom := Tnew_atom wc cl ω
    neg := Tnew_neg wc cl ω
    and := Tnew_and wc cl ω
    allQ := Tnew_allQ wc cl ω hV }

end verification

end PropSnd.Witness
