import PropSnd.Witness.OneNode

/-!
# Round 6 (N7): the generator and the one-node lemmas for a general instance graph

Paper 3, "A regular target": "Replace `J_B` in the construction by the graph giving the
`N`-image of each instance … Hence the same one-node proof gives both quantifier
clauses."

The round-5 generator `gen ω` (N3) and the one-node lemmas (N4) have the instance graph
`J_ω(e,n,z) ⟺ ∃v p (e = ∀v p ∧ ω(n) ∧ z = p[n/v])` built into the program of the
generator. The regular target needs another instance graph. Since the round-5 modules
are kept unchanged, this file states the generator and the one-node lemmas for an
arbitrary fixed graph formula `J : Semisentence ℒₒᵣ 3` in place of `jDef ω`.

**What is reused and what is restated.** Everything of N2–N4 that does not mention the
instance graph is imported and used as it is: quotation `qf`/`qfP` and its substitution
lemmas, disquotation `truth_qf` (N2), the fixed child graphs and leaf test, the wrappers
`Fw`, `Uc`, `Gall` with `replace_Uc`, `replace_Gall`, `replace_Fw`, the slot lemmas,
`replace_qf_fixed`, `qLNeg_fixed`, `qLLeft_fixed`, `qLRight_fixed`, `qE_fixed`,
`Uc_inst_y`, `Uc_body_inst`, `replace_qf_y` (N3), and the private helpers of N3, N4 by
`open private`. Restated here, with the same proofs and `J` in place of `jDef ω`: the
generator program and its clauses, `qJg_fixed`, the free-variable lemmas, the literal
substitution identities at the universal node, `sent_UcJ`, and the one-node lemmas
`guardJ`, `vl_of_nodeJ`, `truth_childJ`, `truth_quantJ`, `vl_leafJ`, `vl_tNegJ`,
`vl_tAndJ`, `vl_tAllJ`. The round-5 construction is the instance `J = jDef ω`
(`gen_eq_genJ`, `Vl_eq_VlJ`).

**No induction involving `T`**: as in N4, each lemma opens a fixed number of source clauses
at one node and applies `guardJ` at the children; the inductions are arithmetic
inductions on codes (`free_genJ`, `gen_eq_genJ`) and the external induction on fixed
graph formulas inside `truth_qf`.
-/

namespace PropSnd.Witness
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Hilbert.Tree
open Code

open private lt_div4 mod4_eqn mod4_neg mod4_and mod4_allQ div4_neg div4_and div4_allQ bname_ne
  from PropSnd.Witness.Generator
open private closed1 closed2 closed3 value1 value2 value3 sent_eqn' from PropSnd.Witness.OneNode

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem j01 : (0 : V) ≠ 1 := by exact_mod_cast (by decide : (0:ℕ) ≠ 1)
private theorem j02 : (0 : V) ≠ 2 := by exact_mod_cast (by decide : (0:ℕ) ≠ 2)
private theorem j21 : (2 : V) ≠ 1 := by exact_mod_cast (by decide : (2:ℕ) ≠ 1)
private theorem j20 : (2 : V) ≠ 0 := by exact_mod_cast (by decide : (2:ℕ) ≠ 0)
private theorem j32 : (3 : V) ≠ 2 := by exact_mod_cast (by decide : (3:ℕ) ≠ 2)

/-! ### The quoted instance graph -/

/-- The quotation of a fixed instance graph `J(y, w, x)`. -/
noncomputable def qJg (J : Semisentence ℒₒᵣ 3) : V := qf bb slotYWX J

/-- The same as a program (opaque, used through `eval_qJgP`). -/
irreducible_def qJgP (J : Semisentence ℒₒᵣ 3) : Program := qfP bb slotYWXP J

@[simp] theorem eval_qJgP (J : Semisentence ℒₒᵣ 3) (x : V) : (qJgP J).eval x = qJg J := by
  rw [qJgP_def, eval_qfP, eval_slotYWXP]; rfl

theorem qJ_eq_qJg (ω : Semisentence ℒₒᵣ 1) : (qJ ω : V) = qJg (jDef ω) := rfl

theorem qJg_fixed (J : Semisentence ℒₒᵣ 3) {z : V} (h0 : z ≠ 0) (h1 : z ≠ 1) (h2 : z ≠ 2) (r : V) :
    replace z r (qJg J) = qJg J := by
  apply replace_qf_fixed; intro i
  cases i using Fin.cases with
  | zero => simp [slotYWX, Ne.symm h1]
  | succ j => cases j using Fin.cases with
    | zero => simp [slotYWX, Ne.symm h2]
    | succ k => cases k using Fin.cases with
      | zero => simp [slotYWX, Ne.symm h0]
      | succ m => exact m.elim0

/-! ### The generator -/

section programs
open Program

/-- One step of the generator, with the instance graph `J`. -/
def genStepJ (J : Semisentence ℒₒᵣ 3) : Program :=
  let d := quot k (constant 4)
  let m := modulo k (constant 4)
  FwP (condEq m one (neg (UcP qLNegP (entry acc d)))
    (condEq m (constant 2)
      (conj (UcP qLLeftP (entry acc (fst d))) (UcP qLRightP (entry acc (snd d))))
      (condEq m (constant 3) (GallP (qJgP J) (entry acc d)) qEP)))

def genProgJ (J : Semisentence ℒₒᵣ 3) : Program := byCode (genStepJ J) arg zero

end programs

/-- The generator with instance graph `J`: the code of `F_λ`. -/
noncomputable def genJ (J : Semisentence ℒₒᵣ 3) (l : V) : V := (genProgJ J).eval l

/-- The code of `G_λ`. -/
noncomputable def genGJ (J : Semisentence ℒₒᵣ 3) (l : V) : V :=
  if l % 4 = 1 then Code.neg (Uc qLNeg (genJ J (l / 4)))
  else if l % 4 = 2 then Code.and (Uc qLLeft (genJ J (π₁ (l / 4)))) (Uc qLRight (genJ J (π₂ (l / 4))))
  else if l % 4 = 3 then Gall (qJg J) (genJ J (l / 4))
  else qE

instance genJDef (J : Semisentence ℒₒᵣ 3) : Language.DefinableFunction₁ ℒₒᵣ (genJ (V := V) J) := by
  unfold genJ; exact progDef (genProgJ J)

private theorem unfoldGenJ (J : Semisentence ℒₒᵣ 3) (l : V) :
    genJ J l = (genStepJ J).eval ⟪l, ⟪Program.tab (genStepJ J) l 0, 0⟫⟫ := by
  unfold genJ genProgJ
  exact Program.eval_below (genStepJ J) Program.arg Program.zero l

private theorem prevGenJ (J : Semisentence ℒₒᵣ 3) (l a : V) (h : a < l) :
    nth (Program.tab (genStepJ J) l 0) a = genJ J a := by
  rw [Program.tab_entry _ _ _ _ h, unfoldGenJ]

private theorem genStepJ_eval (J : Semisentence ℒₒᵣ 3) (l hist : V) :
    (genStepJ J).eval ⟪l, ⟪hist, 0⟫⟫ =
      Fw (if l % 4 = 1 then Code.neg (Uc qLNeg (nth hist (l / 4)))
        else if l % 4 = 2 then
          Code.and (Uc qLLeft (nth hist (π₁ (l / 4)))) (Uc qLRight (nth hist (π₂ (l / 4))))
        else if l % 4 = 3 then Gall (qJg J) (nth hist (l / 4))
        else qE) := by
  by_cases h1 : l % 4 = 1
  · simp [genStepJ, Program.k, Program.acc, h1]
  · by_cases h2 : l % 4 = 2
    · simp [genStepJ, Program.k, Program.acc, h2]
    · by_cases h3 : l % 4 = 3
      · simp [genStepJ, Program.k, Program.acc, h3]
      · simp [genStepJ, Program.k, Program.acc, h1, h2, h3]

/-- The recursion: `F_λ = ∃y (y = x ∧ G_λ)`. -/
theorem genJ_eq (J : Semisentence ℒₒᵣ 3) (l : V) : genJ J l = Fw (genGJ J l) := by
  rw [unfoldGenJ, genStepJ_eval]
  unfold genGJ
  by_cases h1 : l % 4 = 1
  · have hl := lt_div4 (V := V) (l := l) (by rw [h1]; exact _root_.one_ne_zero)
    rw [if_pos h1, if_pos h1, prevGenJ _ _ _ hl]
  · by_cases h2 : l % 4 = 2
    · have hl := lt_div4 (V := V) (l := l) (by rw [h2]; exact_mod_cast (by decide : (2:ℕ) ≠ 0))
      have l1 : π₁ (l / 4) < l := lt_of_le_of_lt (pi₁_le_self _) hl
      have l2 : π₂ (l / 4) < l := lt_of_le_of_lt (pi₂_le_self _) hl
      rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, prevGenJ _ _ _ l1, prevGenJ _ _ _ l2]
    · by_cases h3 : l % 4 = 3
      · have hl := lt_div4 (V := V) (l := l) (by rw [h3]; exact_mod_cast (by decide : (3:ℕ) ≠ 0))
        rw [if_neg h1, if_neg h2, if_pos h3, if_neg h1, if_neg h2, if_pos h3, prevGenJ _ _ _ hl]
      · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h1, if_neg h2, if_neg h3]

@[simp] theorem genGJ_eqn (J : Semisentence ℒₒᵣ 3) (t u : V) : genGJ J (Code.eqn t u) = qE := by
  simp [genGJ, mod4_eqn]

@[simp] theorem genGJ_neg (J : Semisentence ℒₒᵣ 3) (p : V) :
    genGJ J (Code.neg p) = Code.neg (Uc qLNeg (genJ J p)) := by
  simp [genGJ, mod4_neg, div4_neg]

@[simp] theorem genGJ_and (J : Semisentence ℒₒᵣ 3) (p q : V) :
    genGJ J (Code.and p q) = Code.and (Uc qLLeft (genJ J p)) (Uc qLRight (genJ J q)) := by
  simp [genGJ, mod4_and, div4_and]

@[simp] theorem genGJ_allQ (J : Semisentence ℒₒᵣ 3) (v p : V) :
    genGJ J (Code.allQ v p) = Gall (qJg J) (genJ J ⟪v, p⟫) := by
  simp [genGJ, mod4_allQ, div4_allQ, j32]

@[simp] theorem genGJ_tAll (J : Semisentence ℒₒᵣ 3) (κ : V) : genGJ J (tAll κ) = Gall (qJg J) (genJ J κ) := by
  have m : (tAll κ) % 4 = 3 := by simpa [tAll] using Code.tag_mod κ 3 (by decide)
  have d : (tAll κ) / 4 = κ := by simpa [tAll] using Code.tag_div κ 3 (by decide)
  simp [genGJ, m, d, j32]

@[simp] theorem genGJ_zero (J : Semisentence ℒₒᵣ 3) : genGJ J (0 : V) = qE := by simp [genGJ]

/-- **The round-5 generator is the instance `J = J_ω`.** -/
theorem gen_eq_genJ (ω : Semisentence ℒₒᵣ 1) : ∀ l : V, gen ω l = genJ (jDef ω) l := by
  apply paStrong
  · arith_def
  intro l ih
  have hG : genG ω l = genGJ (jDef ω) l := by
    unfold genG genGJ
    by_cases h1 : l % 4 = 1
    · have hl := lt_div4 (V := V) (l := l) (by rw [h1]; exact _root_.one_ne_zero)
      simp only [if_pos h1]
      rw [ih _ hl]
    · by_cases h2 : l % 4 = 2
      · have hl := lt_div4 (V := V) (l := l) (by rw [h2]; exact_mod_cast (by decide : (2:ℕ) ≠ 0))
        simp only [if_neg h1, if_pos h2]
        rw [ih _ (lt_of_le_of_lt (pi₁_le_self _) hl), ih _ (lt_of_le_of_lt (pi₂_le_self _) hl)]
      · by_cases h3 : l % 4 = 3
        · have hl := lt_div4 (V := V) (l := l) (by rw [h3]; exact_mod_cast (by decide : (3:ℕ) ≠ 0))
          simp only [if_neg h1, if_neg h2, if_pos h3]
          rw [ih _ hl, qJ_eq_qJg]
        · simp only [if_neg h1, if_neg h2, if_neg h3]
  rw [gen_eq, genJ_eq, hG]

/-! ### Free variables and literal substitution identities -/

private theorem lt_negF (p : V) : p < Code.neg p := by simpa [Code.neg] using Code.tag_lt p 1 (by decide)
private theorem lt_andL (p q : V) : p < Code.and p q :=
  (le_pair_left _ _).trans_lt (by simpa [Code.and] using Code.tag_lt ⟪p, q⟫ 2 (by decide))
private theorem lt_andR (p q : V) : q < Code.and p q :=
  (le_pair_right _ _).trans_lt (by simpa [Code.and] using Code.tag_lt ⟪p, q⟫ 2 (by decide))
private theorem lt_allQP (v p : V) : ⟪v, p⟫ < Code.allQ v p := by
  simpa [Code.allQ] using Code.tag_lt ⟪v, p⟫ 3 (by decide)

private theorem free_genGJ_of (J : Semisentence ℒₒᵣ 3) (l : V)
    (ih : ∀ κ < l, ∀ z r, z ≠ 0 → replace z r (genJ J κ) = genJ J κ) :
    ∀ z r, z ≠ 1 → replace z r (genGJ J l) = genGJ J l := by
  intro z r hz
  rcases formulaCases l with ⟨t, u, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨v, p, rfl⟩
  · rw [genGJ_eqn]; exact qE_fixed hz r
  · rw [genGJ_neg, Code.sub_neg, replace_Uc]
    split_ifs with e
    · rfl
    · have h0 : z ≠ 0 := fun h => e h.symm
      rw [qLNeg_fixed h0 hz, ih p (lt_negF p) z r h0]
  · rw [genGJ_and, Code.sub_and, replace_Uc, replace_Uc]
    split_ifs with e
    · rfl
    · have h0 : z ≠ 0 := fun h => e h.symm
      rw [qLLeft_fixed h0 hz, qLRight_fixed h0 hz, ih p (lt_andL p q) z r h0,
        ih q (lt_andR p q) z r h0]
  · rw [genGJ_allQ, replace_Gall]
    split_ifs with e
    · rfl
    · push_neg at e
      have h0 : z ≠ 0 := fun h => e.2 h.symm
      have h2 : z ≠ 2 := fun h => e.1 h.symm
      rw [qJg_fixed J h0 hz h2, ih _ (lt_allQP v p) z r h0]

/-- `F_λ` has at most the variable `x = 0` free. -/
theorem free_genJ (J : Semisentence ℒₒᵣ 3) : ∀ l : V, ∀ z r, z ≠ 0 → replace z r (genJ J l) = genJ J l := by
  apply paStrong
  · arith_def
  intro l ih z r hz
  rw [genJ_eq, replace_Fw]
  split_ifs with e
  · rfl
  · rw [Code.sub_variableTerm, if_neg (Ne.symm hz), free_genGJ_of J l ih z r (fun h => e h.symm)]
    rfl

/-- `G_λ` has at most the variable `y = 1` free. -/
theorem free_genGJ (J : Semisentence ℒₒᵣ 3) (l : V) : ∀ z r, z ≠ 1 → replace z r (genGJ J l) = genGJ J l :=
  free_genGJ_of J l fun κ _ => free_genJ J κ

/-- `F_λ[t/x] = ∃y (y = t ∧ G_λ(y))`. -/
theorem genJ_inst (J : Semisentence ℒₒᵣ 3) (l t : V) :
    replace 0 t (genJ J l) = exQ 1 (Code.and (eqn (variableTerm 1) t) (genGJ J l)) := by
  rw [genJ_eq, replace_Fw, if_neg (j01 (V := V)).symm, Code.sub_variableTerm, if_pos rfl,
    free_genGJ J l 0 t j01]

theorem sent_genJ_inst (J : Semisentence ℒₒᵣ 3) (l : V) {t : V} (ht : Code.ClosedTerm t) :
    Sent (replace 0 t (genJ J l)) := by
  rw [genJ_inst]
  intro z r
  by_cases e : (1 : V) = z
  · simp [Code.exQ, e]
  · simp only [Code.exQ, Code.sub_neg, Code.sub_allQ, if_neg e, Code.sub_and, Code.sub_eqn,
      Code.sub_variableTerm, ht z r, free_genGJ J l z r (fun h => e h.symm)]

theorem sent_genGJ_inst (J : Semisentence ℒₒᵣ 3) (l : V) {r : V} (hr : Code.ClosedTerm r) :
    Sent (replace 1 r (genGJ J l)) := by
  apply (Code.sent_iff_bounded _).mpr
  intro z _
  by_cases e : z = 1
  · subst e; exact Subst.replace_replace_same hr 0 _
  · rw [Subst.replace_comm e (fun _ _ => Code.sub_zero _ _) hr, free_genGJ J l z 0 e]

theorem GallJ_inst_y (J : Semisentence ℒₒᵣ 3) (r F : V) (hF : replace 1 r F = F) :
    replace 1 r (Gall (qJg J) F) = Gall (qf bb ![r, variableTerm 2, variableTerm 0] J) F := by
  rw [replace_Gall, if_neg (by push_neg; exact ⟨j21, j01⟩), qJg, replace_qf_y, slotYWX_inst, hF]

@[simp] theorem genGJ_neg_inst (J : Semisentence ℒₒᵣ 3) (p r : V) :
    replace 1 r (genGJ J (Code.neg p)) = Code.neg (Uc (qf bb ![r, variableTerm 0] lNegDef) (genJ J p)) := by
  rw [genGJ_neg, Code.sub_neg, qLNeg, Uc_inst_y r _ _ (free_genJ J p 1 r j01.symm)]

@[simp] theorem genGJ_and_inst (J : Semisentence ℒₒᵣ 3) (p q r : V) :
    replace 1 r (genGJ J (Code.and p q)) =
      Code.and (Uc (qf bb ![r, variableTerm 0] lLeftDef) (genJ J p))
        (Uc (qf bb ![r, variableTerm 0] lRightDef) (genJ J q)) := by
  rw [genGJ_and, Code.sub_and, qLLeft, qLRight, Uc_inst_y r _ _ (free_genJ J p 1 r j01.symm),
    Uc_inst_y r _ _ (free_genJ J q 1 r j01.symm)]

@[simp] theorem genGJ_tAll_inst (J : Semisentence ℒₒᵣ 3) (κ r : V) :
    replace 1 r (genGJ J (tAll κ)) = Gall (qf bb ![r, variableTerm 2, variableTerm 0] J) (genJ J κ) := by
  rw [genGJ_tAll, GallJ_inst_y J r _ (free_genJ J κ 1 r j01.symm)]

/-- The universal node after substituting `s₁` for `w`. -/
theorem Gall_body_inst_wJ {r s₁ : V} (hr : Code.ClosedTerm r) (J : Semisentence ℒₒᵣ 3) (F : V)
    (hF : replace 2 s₁ F = F) :
    replace 2 s₁ (allQ 0 (imp (qf bb ![r, variableTerm 2, variableTerm 0] J) F)) =
      allQ 0 (imp (qf bb ![r, s₁, variableTerm 0] J) F) := by
  simp only [Code.sub_allQ, if_neg j02, Code.imp, Sequent.Connectives.imp, Code.conn, Code.sub_neg,
    Code.sub_and, hF]
  rw [replace_qf_slot bb (fun m => by simpa using bname_ne (V := V) 2 (by decide) m)]
  congr 4; funext i
  cases i using Fin.cases with
  | zero => simpa using hr 2 s₁
  | succ j => cases j using Fin.cases with
    | zero => simp
    | succ k => cases k using Fin.cases with
      | zero => simp
      | succ m => exact m.elim0

/-- The universal node after substituting `s₂` for `x`. -/
theorem Gall_body_inst_xJ {r s₁ s₂ : V} (hr : Code.ClosedTerm r) (hs : Code.ClosedTerm s₁)
    (J : Semisentence ℒₒᵣ 3) (F : V) :
    replace 0 s₂ (imp (qf bb ![r, s₁, variableTerm 0] J) F) =
      imp (qf bb ![r, s₁, s₂] J) (replace 0 s₂ F) := by
  simp only [Code.imp, Sequent.Connectives.imp, Code.conn, Code.sub_neg, Code.sub_and]
  rw [replace_qf_slot bb (fun m => by simpa using bname_ne (V := V) 0 (by decide) m)]
  congr 3; funext i
  cases i using Fin.cases with
  | zero => simpa using hr 0 s₂
  | succ j => cases j using Fin.cases with
    | zero => simpa using hs 0 s₂
    | succ k => cases k using Fin.cases with
      | zero => simp
      | succ m => exact m.elim0

/-- `∃x (L(r,x) ∧ F_κ(x))` is a sentence for closed `r`. -/
theorem sent_UcJ {r : V} (hr : Code.ClosedTerm r) (L : Semisentence ℒₒᵣ 2) (κ : V) (J : Semisentence ℒₒᵣ 3) :
    Sent (Uc (qf bb ![r, variableTerm 0] L) (genJ J κ)) := by
  intro x s
  rw [replace_Uc]
  split_ifs with e
  · rfl
  · have hx : x ≠ 0 := fun h => e h.symm
    rw [free_genJ J κ x s hx, replace_qf_fixed]
    intro i
    cases i using Fin.cases with
    | zero => simpa using hr x s
    | succ j => cases j using Fin.cases with
      | zero => simp [Ne.symm hx]
      | succ k => exact k.elim0

/-! ### The one-node lemmas -/

/-- `V_λ(a) = T(F_λ(ā))` for the generator with instance graph `J`. -/
def VlJ (T : V → Prop) (J : Semisentence ℒₒᵣ 3) (l a : V) : Prop := T (replace 0 (num a) (genJ J l))

/-- The round-5 `V_λ` is the instance `J = J_ω`. -/
theorem Vl_eq_VlJ (T : V → Prop) (ω : Semisentence ℒₒᵣ 1) : Vl T ω = VlJ T (jDef ω) := by
  funext l a; unfold Vl VlJ; rw [gen_eq_genJ]

section verification
variable {W T : V → Prop} (wc : WitnessClass W) (cl : WClauses W T) (J : Semisentence ℒₒᵣ 3)
include wc cl

theorem truth_gen_openJ (l : V) {t : V} (ht : Code.ClosedTerm t) :
    T (replace 0 t (genJ J l)) ↔ ∃ s, W s ∧ value s = value t ∧ T (replace 1 s (genGJ J l)) := by
  have hs := sent_genJ_inst J l ht
  rw [genJ_inst] at hs ⊢
  rw [cl.truth_exQ wc hs]
  apply exists_congr; intro s
  constructor
  · rintro ⟨hW, h⟩
    have cs := wc.closed s hW
    rw [Code.sub_and, Code.sub_eqn, Code.sub_variableTerm, if_pos rfl, ht 1 s,
      cl.and _ _ (sent_eqn' cs ht) (sent_genGJ_inst J l cs), cl.atom _ _ cs ht] at h
    exact ⟨hW, h.1, h.2⟩
  · rintro ⟨hW, hv, h⟩
    have cs := wc.closed s hW
    refine ⟨hW, ?_⟩
    rw [Code.sub_and, Code.sub_eqn, Code.sub_variableTerm, if_pos rfl, ht 1 s,
      cl.and _ _ (sent_eqn' cs ht) (sent_genGJ_inst J l cs), cl.atom _ _ cs ht]
    exact ⟨hv, h⟩

/-- **Lemma 2 (`guard`)** for the generator with instance graph `J`. -/
theorem guardJ (l : V) {t : V} (ht : Code.ClosedTerm t) : T (replace 0 t (genJ J l)) ↔ VlJ T J l (value t) := by
  unfold VlJ
  rw [truth_gen_openJ wc cl J l ht, truth_gen_openJ wc cl J l (num_closed _), val_num]

theorem vl_of_nodeJ (l : V) (C : V → Prop)
    (hC : ∀ r, Code.ClosedTerm r → (T (replace 1 r (genGJ J l)) ↔ C (value r))) (a : V) :
    VlJ T J l a ↔ C a := by
  unfold VlJ
  rw [truth_gen_openJ wc cl J l (num_closed a), val_num]
  constructor
  · rintro ⟨s, hW, hv, h⟩; rw [← hv]; exact (hC s (wc.closed s hW)).mp h
  · intro h
    obtain ⟨s, hW, rfl⟩ := wc.cover a
    exact ⟨s, hW, rfl, (hC s (wc.closed s hW)).mpr h⟩

/-- **(child)** for the generator with instance graph `J`. -/
theorem truth_childJ {r : V} (hr : Code.ClosedTerm r) (L : Semisentence ℒₒᵣ 2) (κ : V) :
    T (Uc (qf bb ![r, variableTerm 0] L) (genJ J κ)) ↔
      ∃ z, Semiformula.Evalbm V ![value r, z] L ∧ VlJ T J κ z := by
  have hs := sent_UcJ hr L κ J
  unfold Uc at hs ⊢
  rw [cl.truth_exQ wc hs]
  have key : ∀ s, W s → (T (replace 0 s (Code.and (qf bb ![r, variableTerm 0] L) (genJ J κ))) ↔
      Semiformula.Evalbm V ![value r, value s] L ∧ VlJ T J κ (value s)) := by
    intro s hW
    have cs := wc.closed s hW
    rw [Uc_body_inst hr, cl.and _ _ (sent_qf bb (closed2 hr cs) L) (sent_genJ_inst J κ cs),
      truth_qf wc cl bb L _ (closed2 hr cs), value2, guardJ wc cl J κ cs]
  constructor
  · rintro ⟨s, hW, h⟩; exact ⟨_, (key s hW).mp h⟩
  · rintro ⟨z, h⟩
    obtain ⟨s, hW, rfl⟩ := wc.cover z
    exact ⟨s, hW, (key s hW).mpr h⟩

/-- **(quant)**, universal form, for the instance graph `J`:
`T(G_{∀κ}(r)) ↔ ∀n ∀z (J(r°,n,z) → V_κ(z))` for closed `r`. -/
theorem truth_quantJ {r : V} (hr : Code.ClosedTerm r) (κ : V) :
    T (replace 1 r (genGJ J (tAll κ))) ↔
      ∀ n z, Semiformula.Evalbm V ![value r, n, z] J → VlJ T J κ z := by
  have hs := sent_genGJ_inst J (tAll κ) hr
  rw [genGJ_tAll_inst] at hs ⊢
  unfold Gall at hs ⊢
  rw [cl.allQ _ _ hs]
  have inner : ∀ s₁, W s₁ →
      (T (replace 2 s₁ (allQ 0 (imp (qf bb ![r, variableTerm 2, variableTerm 0] J) (genJ J κ)))) ↔
        ∀ z, Semiformula.Evalbm V ![value r, value s₁, z] J → VlJ T J κ z) := by
    intro s₁ hW₁
    have c₁ := wc.closed s₁ hW₁
    have hs₁ := Subst.sentInstanceTerm hs c₁
    rw [Gall_body_inst_wJ hr J _ (free_genJ J κ 2 s₁ j20)] at hs₁ ⊢
    rw [cl.allQ _ _ hs₁]
    have key : ∀ s₂, W s₂ →
        (T (replace 0 s₂ (imp (qf bb ![r, s₁, variableTerm 0] J) (genJ J κ))) ↔
          (Semiformula.Evalbm V ![value r, value s₁, value s₂] J → VlJ T J κ (value s₂))) := by
      intro s₂ hW₂
      have c₂ := wc.closed s₂ hW₂
      rw [Gall_body_inst_xJ hr c₁, cl.toAtomBool.impl (sent_qf bb (closed3 hr c₁ c₂) _)
        (sent_genJ_inst J κ c₂), truth_qf wc cl bb _ _ (closed3 hr c₁ c₂), value3, guardJ wc cl J κ c₂]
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

theorem vl_leafJ (a : V) :
    VlJ T J 0 a ↔ ∃ l r, a = eqn l r ∧ Code.ClosedTerm l ∧ Code.ClosedTerm r ∧ value l = value r := by
  refine vl_of_nodeJ wc cl J 0
    (fun a => ∃ l r, a = eqn l r ∧ Code.ClosedTerm l ∧ Code.ClosedTerm r ∧ value l = value r)
    (fun r hr => ?_) a
  rw [genGJ_zero, qE, replace_qf_y, slotY_inst, truth_qf wc cl bb eqDef _ (closed1 hr), value1,
    eval_eqDef]

theorem vl_tNegJ (κ a : V) : VlJ T J (tNeg κ) a ↔ ¬ ∃ z, a = Code.neg z ∧ VlJ T J κ z := by
  refine vl_of_nodeJ wc cl J (tNeg κ) (fun a => ¬ ∃ z, a = Code.neg z ∧ VlJ T J κ z) (fun r hr => ?_) a
  change T (replace 1 r (genGJ J (Code.neg κ))) ↔ _
  rw [genGJ_neg_inst, cl.neg _ (sent_UcJ hr lNegDef κ J), truth_childJ wc cl J hr]
  simp only [eval_lNegDef]

theorem vl_tAndJ (κ η a : V) :
    VlJ T J (tAnd κ η) a ↔
      (∃ z, (∃ q, a = Code.and z q) ∧ VlJ T J κ z) ∧ (∃ z, (∃ p, a = Code.and p z) ∧ VlJ T J η z) := by
  refine vl_of_nodeJ wc cl J (tAnd κ η)
    (fun a => (∃ z, (∃ q, a = Code.and z q) ∧ VlJ T J κ z) ∧ (∃ z, (∃ p, a = Code.and p z) ∧ VlJ T J η z))
    (fun r hr => ?_) a
  change T (replace 1 r (genGJ J (Code.and κ η))) ↔ _
  rw [genGJ_and_inst, cl.and _ _ (sent_UcJ hr lLeftDef κ J) (sent_UcJ hr lRightDef η J),
    truth_childJ wc cl J hr, truth_childJ wc cl J hr]
  simp only [eval_lLeftDef, eval_lRightDef]

theorem vl_tAllJ (κ a : V) :
    VlJ T J (tAll κ) a ↔ ∀ n z, Semiformula.Evalbm V ![a, n, z] J → VlJ T J κ z :=
  vl_of_nodeJ wc cl J (tAll κ) (fun a => ∀ n z, Semiformula.Evalbm V ![a, n, z] J → VlJ T J κ z)
    (fun _ hr => truth_quantJ wc cl J hr κ) a

end verification

end PropSnd.Witness
