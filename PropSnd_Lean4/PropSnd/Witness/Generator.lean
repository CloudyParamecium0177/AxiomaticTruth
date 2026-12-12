import PropSnd.Witness.FixedFormula

/-!
# Round 5 (N3): the formula generator on internal logical trees

Paper 2, proof of Proposition `witness-classes`; paper 3, §2 ("the following recursion
defines a code function `f_B(λ)`"). In an arbitrary model of PA, for every internal
code `λ` (standard or not):

    F_λ(x) = ∃y (y = x ∧ G_λ(y)),
    G_leaf(y) = E(y),
    G_{¬κ}(y) = ¬U_{L¬,κ}(y),
    G_{κ∧η}(y) = U_{L₀,κ}(y) ∧ U_{L₁,η}(y),
    G_{∀κ}(y) = ∀w ∀x (J_V(y,w,x) → F_κ(x)),
    U_{L,κ}(y) = ∃x (L(y,x) ∧ F_κ(x)).

`gen ω λ` is the code of `F_λ`, `genG ω λ` the code of `G_λ`; `gen` is one
course-of-values recursion on tree codes (`Program.byCode`), so its graph is a fixed
parameter-free arithmetic formula.

**Choices recorded for the audit.**
* Presentation `¬,∧,∀` (D1): `∃`, `∨`, `→` are the abbreviations of `Code`; trees have
  only `¬`, `∧`, `∀` nodes (`Tree.sk`). The universal node is paper 2's
  `∀w∀x(J_V → F)` (D2); paper 3 writes `¬∃w∃x(J_B ∧ ¬F)`, which in the `¬,∧,∀`
  presentation differs from it by double negations. Only the truth condition of the
  node is used later, and it is verified for the code built here.
* `x, y, w` are the variables `0, 1, 2`. The fixed graph formulas are quoted with the
  binder base `3` (`FixedFormula.qf`), so their bound variables avoid `x, y, w`.
* `J_V` is parametrized by a fixed formula `ω` defining the target class `V`:
  `J_ω(e,n,z) ⟺ ∃v p (e = ∀v p ∧ ω(n) ∧ z = p[n/v])`. The leaf test `E(e)` says that
  `e` is a closed equation with equal values; `L¬`, `L₀`, `L₁` are the child graphs.
  All domain conditions are inside these formulas.

**Results.**
* `gen_eq`, `genG_eqn`, `genG_neg`, `genG_and`, `genG_allQ`: the recursion clauses.
* `free_gen`, `free_genG`: `F_λ` has at most `x` free and `G_λ` at most `y`
  (`replace z r F_λ = F_λ` for `z ≠ x`; PA strong induction on `λ`).
* Literal substitution identities: `gen_inst` (`F_λ[t/x] = ∃y (y = t ∧ G_λ)`, any
  code `t`), `genG_neg_inst`, `genG_and_inst`, `genG_tAll_inst`, `genG_eqn_inst`
  (`G_λ[r/y]` at each node: the parent substitution reaches the first argument of the
  graph formula and stops at the child's `∃y`), and inside a node `Uc_body_inst`,
  `Gall_body_inst_w`, `Gall_body_inst_x` (instances of the bound `x`, `w`).
* Sentencehood: `sent_gen_inst` (`F_λ[t/x]` for closed `t`), `sent_genG_inst`
  (`G_λ[r/y]` for closed `r`).
All inductions are arithmetic inductions on codes; no truth predicate occurs here.
-/

namespace PropSnd.Witness
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Hilbert.Tree
open Code

open private closedTermDef valGraph eval_closedTerm from PropSnd.Arithmetic.Theory

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-! ### Quotation by programs -/

/-- `qt` as a program. -/
def qtP (a : Fin n → Program) : Semiterm ℒₒᵣ Empty n → Program
  | #i => a i
  | &x => x.elim
  | .func .zero _ => .zero
  | .func .one _ => Program.succTerm .zero
  | .func .add v => Program.addTerm (qtP a (v 0)) (qtP a (v 1))
  | .func .mul v => Program.mulTerm (qtP a (v 0)) (qtP a (v 1))

def qltP (z s t : Program) : Program :=
  Program.exQ z (Program.eqn (Program.addTerm (Program.succTerm (Program.varTerm z)) s) t)

/-- `qf` as a program. -/
def qfP (b : ℕ) : {n : ℕ} → (Fin n → Program) → Semisentence ℒₒᵣ n → Program
  | _, _, .verum => Program.eqn .zero .zero
  | _, _, .falsum => Program.neg (Program.eqn .zero .zero)
  | _, a, .rel .eq v => Program.eqn (qtP a (v 0)) (qtP a (v 1))
  | n, a, .rel .lt v => qltP (Program.constant (b + n)) (qtP a (v 0)) (qtP a (v 1))
  | _, a, .nrel .eq v => Program.neg (Program.eqn (qtP a (v 0)) (qtP a (v 1)))
  | n, a, .nrel .lt v => Program.neg (qltP (Program.constant (b + n)) (qtP a (v 0)) (qtP a (v 1)))
  | _, a, .and φ ψ => Program.conj (qfP b a φ) (qfP b a ψ)
  | _, a, .or φ ψ => Program.disj (qfP b a φ) (qfP b a ψ)
  | n, a, .all φ => Program.allQ (Program.constant (b + n))
      (qfP b (Program.varTerm (Program.constant (b + n)) :> a) φ)
  | n, a, .ex φ => Program.exQ (Program.constant (b + n))
      (qfP b (Program.varTerm (Program.constant (b + n)) :> a) φ)

@[simp] theorem interp_allQ (p q : Program) (x : V) :
    (Program.allQ p q).eval x = Code.allQ (p.eval x) (q.eval x) := by
  simp [Program.allQ, Program.tag, Code.allQ]

@[simp] theorem interp_exQ (p q : Program) (x : V) :
    (Program.exQ p q).eval x = Code.exQ (p.eval x) (q.eval x) := by
  simp [Program.exQ, Code.exQ]

theorem eval_qtP (a : Fin n → Program) (x : V) : ∀ t : Semiterm ℒₒᵣ Empty n,
    (qtP a t).eval x = qt (fun i => (a i).eval x) t
  | #i => rfl
  | &e => e.elim
  | .func .zero _ => by simp [qtP, qt]
  | .func .one _ => by simp [qtP, qt]
  | .func .add v => by simp [qtP, qt, eval_qtP a x (v 0), eval_qtP a x (v 1)]
  | .func .mul v => by simp [qtP, qt, eval_qtP a x (v 0), eval_qtP a x (v 1)]

private theorem cons_eval (p : Program) (a : Fin n → Program) (x : V) :
    (fun i => ((p :> a) i).eval x) = (p.eval x :> fun i => (a i).eval x) := by
  funext i; cases i using Fin.cases <;> simp

theorem eval_qfP (b : ℕ) (x : V) : ∀ {n : ℕ} (a : Fin n → Program) (φ : Semisentence ℒₒᵣ n),
    (qfP b a φ).eval x = qf b (fun i => (a i).eval x) φ
  | _, _, .verum => by simp [qfP, qf]
  | _, _, .falsum => by simp [qfP, qf]
  | _, a, .rel .eq v => by simp [qfP, qf, eval_qtP]
  | _, a, .rel .lt v => by simp [qfP, qf, qltP, qlt, eval_qtP]
  | _, a, .nrel .eq v => by simp [qfP, qf, eval_qtP]
  | _, a, .nrel .lt v => by simp [qfP, qf, qltP, qlt, eval_qtP]
  | _, a, .and φ ψ => by simp [qfP, qf, eval_qfP b x a φ, eval_qfP b x a ψ]
  | _, a, .or φ ψ => by simp [qfP, qf, eval_qfP b x a φ, eval_qfP b x a ψ]
  | _, a, .all φ => by
    simp only [qfP, qf, interp_allQ, Program.eval_constant, eval_qfP b x _ φ, cons_eval, interp_var]
  | _, a, .ex φ => by
    simp only [qfP, qf, interp_exQ, Program.eval_constant, eval_qfP b x _ φ, cons_eval, interp_var]

/-! ### The fixed graph formulas -/

/-- `L¬(e,z)`: `e = ¬z`. -/
def lNegDef : Semisentence ℒₒᵣ 2 := “e z. e = z * 4 + 1”
/-- `L₀(e,z)`: `e = z ∧ q` for some `q`. -/
def lLeftDef : Semisentence ℒₒᵣ 2 := “e z. ∃ q u, !pairDef u z q ∧ e = u * 4 + 2”
/-- `L₁(e,z)`: `e = p ∧ z` for some `p`. -/
def lRightDef : Semisentence ℒₒᵣ 2 := “e z. ∃ p u, !pairDef u p z ∧ e = u * 4 + 2”
/-- `E(e)`: `e` is a closed equation whose sides have equal values. -/
def eqDef : Semisentence ℒₒᵣ 1 :=
  “e. ∃ l r u a, !pairDef u l r ∧ e = u * 4 ∧ !closedTermDef l ∧ !closedTermDef r ∧
    !valGraph a l ∧ !valGraph a r”
/-- `J_ω(e,n,z)`: `e = ∀v p`, `ω(n)` and `z = p[n/v]`. -/
def jDef (ω : Semisentence ℒₒᵣ 1) : Semisentence ℒₒᵣ 3 :=
  “e n z. ∃ v p u, !pairDef u v p ∧ e = u * 4 + 3 ∧ !ω n ∧ !(ternaryApp subProg) z v n p”

@[simp] theorem eval_lNegDef (e z : V) : Semiformula.Evalbm V ![e, z] lNegDef ↔ e = Code.neg z := by
  simp [lNegDef, Code.neg]

@[simp] theorem eval_lLeftDef (e z : V) :
    Semiformula.Evalbm V ![e, z] lLeftDef ↔ ∃ q, e = Code.and z q := by
  simp [lLeftDef, Code.and]

@[simp] theorem eval_lRightDef (e z : V) :
    Semiformula.Evalbm V ![e, z] lRightDef ↔ ∃ p, e = Code.and p z := by
  simp [lRightDef, Code.and]

@[simp] theorem eval_eqDef (e : V) :
    Semiformula.Evalbm V ![e] eqDef ↔
      ∃ l r, e = Code.eqn l r ∧ Code.ClosedTerm l ∧ Code.ClosedTerm r ∧ value l = value r := by
  simp [eqDef, Code.eqn, valGraph, (Program.impl (V := V) (Program.byCode valueStep .arg .zero)).spec.iff]
  constructor
  · rintro ⟨l, r, h, hl, hr, hv⟩; exact ⟨l, r, h, hl, hr, hv⟩
  · rintro ⟨l, r, h, hl, hr, hv⟩; exact ⟨l, r, h, hl, hr, hv⟩

@[simp] theorem eval_jDef (ω : Semisentence ℒₒᵣ 1) (e n z : V) :
    Semiformula.Evalbm V ![e, n, z] (jDef ω) ↔
      ∃ v p, e = Code.allQ v p ∧ Semiformula.Evalbm V ![n] ω ∧ z = replace v n p := by
  simp [jDef, Code.allQ, subProg]
  constructor
  · rintro ⟨v, p, h1, h2, h3⟩; exact ⟨v, p, h1, by simpa [Matrix.constant_eq_singleton] using h2, h3⟩
  · rintro ⟨v, p, h1, h2, h3⟩; exact ⟨v, p, h1, by simpa [Matrix.constant_eq_singleton] using h2, h3⟩

/-! ### Slot vectors and the quoted graphs -/

/-- Binder base of the quoted graph formulas. -/
abbrev bb : ℕ := 3

/-- The slot vector `(y, x)`. -/
noncomputable def slotYX : Fin 2 → V := ![variableTerm 1, variableTerm 0]
/-- The slot vector `(y, w, x)`. -/
noncomputable def slotYWX : Fin 3 → V := ![variableTerm 1, variableTerm 2, variableTerm 0]
/-- The slot vector `(y)`. -/
noncomputable def slotY : Fin 1 → V := ![variableTerm 1]

def slotYXP : Fin 2 → Program :=
  ![Program.varTerm (Program.constant 1), Program.varTerm (Program.constant 0)]
def slotYWXP : Fin 3 → Program :=
  ![Program.varTerm (Program.constant 1), Program.varTerm (Program.constant 2),
    Program.varTerm (Program.constant 0)]
def slotYP : Fin 1 → Program := ![Program.varTerm (Program.constant 1)]

theorem eval_slotYXP (x : V) : (fun i => (slotYXP i).eval x) = slotYX := by
  funext i
  cases i using Fin.cases with
  | zero => simp [slotYXP, slotYX]
  | succ j => cases j using Fin.cases with
    | zero => simp [slotYXP, slotYX]
    | succ k => exact k.elim0
theorem eval_slotYWXP (x : V) : (fun i => (slotYWXP i).eval x) = slotYWX := by
  funext i
  cases i using Fin.cases with
  | zero => simp [slotYWXP, slotYWX]
  | succ j => cases j using Fin.cases with
    | zero => simp [slotYWXP, slotYWX]
    | succ k => cases k using Fin.cases with
      | zero => simp [slotYWXP, slotYWX]
      | succ m => exact m.elim0
theorem eval_slotYP (x : V) : (fun i => (slotYP i).eval x) = slotY := by
  funext i
  cases i using Fin.cases with
  | zero => simp [slotYP, slotY]
  | succ k => exact k.elim0

/-- The quoted child graphs, leaf test and instance graph. -/
noncomputable def qLNeg : V := qf bb slotYX lNegDef
noncomputable def qLLeft : V := qf bb slotYX lLeftDef
noncomputable def qLRight : V := qf bb slotYX lRightDef
noncomputable def qE : V := qf bb slotY eqDef
noncomputable def qJ (ω : Semisentence ℒₒᵣ 1) : V := qf bb slotYWX (jDef ω)

/-- The quoted graphs as programs. They are opaque constants (`irreducible_def`), used only
through their evaluation lemmas, so that no elaboration step unfolds the fixed formulas. -/
irreducible_def qLNegP : Program := qfP bb slotYXP lNegDef
irreducible_def qLLeftP : Program := qfP bb slotYXP lLeftDef
irreducible_def qLRightP : Program := qfP bb slotYXP lRightDef
irreducible_def qEP : Program := qfP bb slotYP eqDef
irreducible_def qJP (ω : Semisentence ℒₒᵣ 1) : Program := qfP bb slotYWXP (jDef ω)

@[simp] theorem eval_qLNegP (x : V) : qLNegP.eval x = qLNeg := by
  rw [qLNegP_def, eval_qfP, eval_slotYXP]; rfl
@[simp] theorem eval_qLLeftP (x : V) : qLLeftP.eval x = qLLeft := by
  rw [qLLeftP_def, eval_qfP, eval_slotYXP]; rfl
@[simp] theorem eval_qLRightP (x : V) : qLRightP.eval x = qLRight := by
  rw [qLRightP_def, eval_qfP, eval_slotYXP]; rfl
@[simp] theorem eval_qEP (x : V) : qEP.eval x = qE := by
  rw [qEP_def, eval_qfP, eval_slotYP]; rfl
@[simp] theorem eval_qJP (ω : Semisentence ℒₒᵣ 1) (x : V) : (qJP ω).eval x = qJ ω := by
  rw [qJP_def, eval_qfP, eval_slotYWXP]; rfl

/-! ### Wrappers -/

/-- `F = ∃y (y = x ∧ G)`. -/
noncomputable def Fw (G : V) : V := exQ 1 (Code.and (eqn (variableTerm 1) (variableTerm 0)) G)
/-- `U_{L,κ} = ∃x (L ∧ F_κ)`. -/
noncomputable def Uc (L F : V) : V := exQ 0 (Code.and L F)
/-- `∀w ∀x (J → F)`. -/
noncomputable def Gall (J F : V) : V := allQ 2 (allQ 0 (imp J F))

section programs
open Program

def FwP (G : Program) : Program :=
  exQ (constant 1) (conj (eqn (varTerm (constant 1)) (varTerm (constant 0))) G)
def UcP (L F : Program) : Program := exQ (constant 0) (conj L F)
def GallP (J F : Program) : Program := allQ (constant 2) (allQ (constant 0) (imp J F))

/-- One step of the generator on `⟪λ, ⟪table, ω-free parameter⟫⟫`. -/
def genStep (ω : Semisentence ℒₒᵣ 1) : Program :=
  let d := quot k (constant 4)
  let m := modulo k (constant 4)
  FwP (condEq m one (neg (UcP qLNegP (entry acc d)))
    (condEq m (constant 2)
      (conj (UcP qLLeftP (entry acc (fst d))) (UcP qLRightP (entry acc (snd d))))
      (condEq m (constant 3) (GallP (qJP ω) (entry acc d)) qEP)))

def genProg (ω : Semisentence ℒₒᵣ 1) : Program := byCode (genStep ω) arg zero

end programs

@[simp] theorem eval_FwP (G : Program) (x : V) : (FwP G).eval x = Fw (G.eval x) := by
  simp [FwP, Fw]
@[simp] theorem eval_UcP (L F : Program) (x : V) : (UcP L F).eval x = Uc (L.eval x) (F.eval x) := by
  simp [UcP, Uc]
@[simp] theorem eval_GallP (J F : Program) (x : V) : (GallP J F).eval x = Gall (J.eval x) (F.eval x) := by
  simp [GallP, Gall]

/-- The generator: the code of `F_λ`. -/
noncomputable def gen (ω : Semisentence ℒₒᵣ 1) (l : V) : V := (genProg ω).eval l

/-- The code of `G_λ`. -/
noncomputable def genG (ω : Semisentence ℒₒᵣ 1) (l : V) : V :=
  if l % 4 = 1 then Code.neg (Uc qLNeg (gen ω (l / 4)))
  else if l % 4 = 2 then Code.and (Uc qLLeft (gen ω (π₁ (l / 4)))) (Uc qLRight (gen ω (π₂ (l / 4))))
  else if l % 4 = 3 then Gall (qJ ω) (gen ω (l / 4))
  else qE

instance genDef (ω : Semisentence ℒₒᵣ 1) : Language.DefinableFunction₁ ℒₒᵣ (gen (V := V) ω) := by
  unfold gen; exact progDef (genProg ω)

private theorem unfoldGen (ω : Semisentence ℒₒᵣ 1) (l : V) :
    gen ω l = (genStep ω).eval ⟪l, ⟪Program.tab (genStep ω) l 0, 0⟫⟫ := by
  unfold gen genProg
  exact Program.eval_below (genStep ω) Program.arg Program.zero l

private theorem prevGen (ω : Semisentence ℒₒᵣ 1) (l a : V) (h : a < l) :
    nth (Program.tab (genStep ω) l 0) a = gen ω a := by
  rw [Program.tab_entry _ _ _ _ h, unfoldGen]

private theorem lt_div4 {l : V} (h : l % 4 ≠ 0) : l / 4 < l := by
  have h4 : (0 : V) < 4 := by exact_mod_cast (by decide : (0:ℕ) < 4)
  have e := div_add_mod l 4
  have pos : 0 < l % 4 := pos_iff_ne_zero.mpr h
  calc l / 4 ≤ 4 * (l / 4) := le_mul_of_one_le_left (zero_le _) (by exact_mod_cast (by decide : (1:ℕ) ≤ 4))
    _ < 4 * (l / 4) + l % 4 := lt_add_of_pos_right _ pos
    _ = l := e

private theorem genStep_eval (ω : Semisentence ℒₒᵣ 1) (l hist : V) :
    (genStep ω).eval ⟪l, ⟪hist, 0⟫⟫ =
      Fw (if l % 4 = 1 then Code.neg (Uc qLNeg (nth hist (l / 4)))
        else if l % 4 = 2 then
          Code.and (Uc qLLeft (nth hist (π₁ (l / 4)))) (Uc qLRight (nth hist (π₂ (l / 4))))
        else if l % 4 = 3 then Gall (qJ ω) (nth hist (l / 4))
        else qE) := by
  by_cases h1 : l % 4 = 1
  · simp [genStep, Program.k, Program.acc, h1]
  · by_cases h2 : l % 4 = 2
    · simp [genStep, Program.k, Program.acc, h2]
    · by_cases h3 : l % 4 = 3
      · simp [genStep, Program.k, Program.acc, h3]
      · simp [genStep, Program.k, Program.acc, h1, h2, h3]

/-- The recursion: `F_λ = ∃y (y = x ∧ G_λ)`. -/
theorem gen_eq (ω : Semisentence ℒₒᵣ 1) (l : V) : gen ω l = Fw (genG ω l) := by
  rw [unfoldGen, genStep_eval]
  unfold genG
  by_cases h1 : l % 4 = 1
  · have hl := lt_div4 (V := V) (l := l) (by rw [h1]; exact _root_.one_ne_zero)
    rw [if_pos h1, if_pos h1, prevGen _ _ _ hl]
  · by_cases h2 : l % 4 = 2
    · have hl := lt_div4 (V := V) (l := l) (by rw [h2]; exact_mod_cast (by decide : (2:ℕ) ≠ 0))
      have l1 : π₁ (l / 4) < l := lt_of_le_of_lt (pi₁_le_self _) hl
      have l2 : π₂ (l / 4) < l := lt_of_le_of_lt (pi₂_le_self _) hl
      rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, prevGen _ _ _ l1, prevGen _ _ _ l2]
    · by_cases h3 : l % 4 = 3
      · have hl := lt_div4 (V := V) (l := l) (by rw [h3]; exact_mod_cast (by decide : (3:ℕ) ≠ 0))
        rw [if_neg h1, if_neg h2, if_pos h3, if_neg h1, if_neg h2, if_pos h3, prevGen _ _ _ hl]
      · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h1, if_neg h2, if_neg h3]

/-! ### The clauses at code constructors -/

private theorem mod4_eqn (t u : V) : (Code.eqn t u) % 4 = 0 := by simp [Code.eqn]
private theorem mod4_neg (p : V) : (Code.neg p) % 4 = 1 := by simp [Code.neg]
private theorem mod4_and (p q : V) : (Code.and p q) % 4 = 2 := by
  simpa [Code.and] using Code.tag_mod ⟪p, q⟫ 2 (by decide)
private theorem mod4_allQ (v p : V) : (Code.allQ v p) % 4 = 3 := by
  simpa [Code.allQ] using Code.tag_mod ⟪v, p⟫ 3 (by decide)
private theorem div4_neg (p : V) : (Code.neg p) / 4 = p := by
  simpa [Code.neg] using Code.tag_div p 1 (by decide)
private theorem div4_and (p q : V) : (Code.and p q) / 4 = ⟪p, q⟫ := by
  simpa [Code.and] using Code.tag_div ⟪p, q⟫ 2 (by decide)
private theorem div4_allQ (v p : V) : (Code.allQ v p) / 4 = ⟪v, p⟫ := by
  simpa [Code.allQ] using Code.tag_div ⟪v, p⟫ 3 (by decide)
private theorem two_ne_one' : (2 : V) ≠ 1 := by exact_mod_cast (by decide : (2:ℕ) ≠ 1)
private theorem three_ne_one' : (3 : V) ≠ 1 := by exact_mod_cast (by decide : (3:ℕ) ≠ 1)
private theorem three_ne_two' : (3 : V) ≠ 2 := by exact_mod_cast (by decide : (3:ℕ) ≠ 2)
private theorem zero_ne_one' : (0 : V) ≠ 1 := by exact_mod_cast (by decide : (0:ℕ) ≠ 1)
private theorem zero_ne_two' : (0 : V) ≠ 2 := by exact_mod_cast (by decide : (0:ℕ) ≠ 2)
private theorem zero_ne_three' : (0 : V) ≠ 3 := by exact_mod_cast (by decide : (0:ℕ) ≠ 3)

@[simp] theorem genG_eqn (ω : Semisentence ℒₒᵣ 1) (t u : V) : genG ω (Code.eqn t u) = qE := by
  simp [genG, mod4_eqn]

@[simp] theorem genG_neg (ω : Semisentence ℒₒᵣ 1) (p : V) :
    genG ω (Code.neg p) = Code.neg (Uc qLNeg (gen ω p)) := by
  simp [genG, mod4_neg, div4_neg]

@[simp] theorem genG_and (ω : Semisentence ℒₒᵣ 1) (p q : V) :
    genG ω (Code.and p q) = Code.and (Uc qLLeft (gen ω p)) (Uc qLRight (gen ω q)) := by
  simp [genG, mod4_and, div4_and]

@[simp] theorem genG_allQ (ω : Semisentence ℒₒᵣ 1) (v p : V) :
    genG ω (Code.allQ v p) = Gall (qJ ω) (gen ω ⟪v, p⟫) := by
  simp [genG, mod4_allQ, div4_allQ, three_ne_two']

/-- On logical trees: the child of `tAll κ` is `κ`. -/
@[simp] theorem genG_tAll (ω : Semisentence ℒₒᵣ 1) (κ : V) : genG ω (tAll κ) = Gall (qJ ω) (gen ω κ) := by
  have m : (tAll κ) % 4 = 3 := by simpa [tAll] using Code.tag_mod κ 3 (by decide)
  have d : (tAll κ) / 4 = κ := by simpa [tAll] using Code.tag_div κ 3 (by decide)
  simp [genG, m, d, three_ne_two']

@[simp] theorem genG_tNeg (ω : Semisentence ℒₒᵣ 1) (κ : V) : genG ω (tNeg κ) = Code.neg (Uc qLNeg (gen ω κ)) :=
  genG_neg ω κ

@[simp] theorem genG_tAnd (ω : Semisentence ℒₒᵣ 1) (κ η : V) :
    genG ω (tAnd κ η) = Code.and (Uc qLLeft (gen ω κ)) (Uc qLRight (gen ω η)) :=
  genG_and ω κ η

@[simp] theorem genG_zero (ω : Semisentence ℒₒᵣ 1) : genG ω (0 : V) = qE := by simp [genG]

/-! ### Substitution into the wrappers and the quoted graphs -/

theorem replace_Uc (z r L F : V) :
    replace z r (Uc L F) = if (0 : V) = z then Uc L F else Uc (replace z r L) (replace z r F) := by
  by_cases e : (0 : V) = z
  · simp [Uc, Code.exQ, e]
  · simp [Uc, Code.exQ, e]

theorem replace_Gall (z r J F : V) :
    replace z r (Gall J F) =
      if (2 : V) = z ∨ (0 : V) = z then Gall J F else Gall (replace z r J) (replace z r F) := by
  by_cases e2 : (2 : V) = z
  · simp [Gall, e2]
  · by_cases e0 : (0 : V) = z
    · simp [Gall, e0, e2]
    · simp [Gall, e0, e2, Code.imp, Sequent.Connectives.imp, Code.conn]

theorem replace_Fw (z r G : V) :
    replace z r (Fw G) =
      if (1 : V) = z then Fw G
      else exQ 1 (Code.and (eqn (variableTerm 1) (replaceTerm z r (variableTerm 0))) (replace z r G)) := by
  by_cases e : (1 : V) = z
  · simp [Fw, Code.exQ, e]
  · simp [Fw, Code.exQ, e]

/-- A quotation whose slot codes are unchanged by a substitution is unchanged. -/
theorem replace_qf_fixed {z r : V} {a : Fin n → V} (h : ∀ i, replaceTerm z r (a i) = a i)
    (φ : Semisentence ℒₒᵣ n) : replace z r (qf bb a φ) = qf bb a φ := by
  rw [replace_qf bb z r a φ (fun _ _ _ => h)]; congr 1; funext i; exact h i

private theorem bname_ne (k : ℕ) (hk : k < 3) (m : ℕ) : ((k : ℕ) : V) ≠ bname bb m := by
  intro e
  have e' : k = 3 + m := by exact_mod_cast (show ((k : ℕ) : V) = ((3 + m : ℕ) : V) from e)
  omega

theorem qLNeg_fixed {z : V} (h0 : z ≠ 0) (h1 : z ≠ 1) (r : V) : replace z r qLNeg = qLNeg := by
  apply replace_qf_fixed; intro i
  cases i using Fin.cases with
  | zero => simp [slotYX, Ne.symm h1]
  | succ j => cases j using Fin.cases with
    | zero => simp [slotYX, Ne.symm h0]
    | succ k => exact k.elim0

theorem qLLeft_fixed {z : V} (h0 : z ≠ 0) (h1 : z ≠ 1) (r : V) : replace z r qLLeft = qLLeft := by
  apply replace_qf_fixed; intro i
  cases i using Fin.cases with
  | zero => simp [slotYX, Ne.symm h1]
  | succ j => cases j using Fin.cases with
    | zero => simp [slotYX, Ne.symm h0]
    | succ k => exact k.elim0

theorem qLRight_fixed {z : V} (h0 : z ≠ 0) (h1 : z ≠ 1) (r : V) : replace z r qLRight = qLRight := by
  apply replace_qf_fixed; intro i
  cases i using Fin.cases with
  | zero => simp [slotYX, Ne.symm h1]
  | succ j => cases j using Fin.cases with
    | zero => simp [slotYX, Ne.symm h0]
    | succ k => exact k.elim0

theorem qE_fixed {z : V} (h1 : z ≠ 1) (r : V) : replace z r qE = qE := by
  apply replace_qf_fixed; intro i
  cases i using Fin.cases with
  | zero => simp [slotY, Ne.symm h1]
  | succ k => exact k.elim0

theorem qJ_fixed (ω : Semisentence ℒₒᵣ 1) {z : V} (h0 : z ≠ 0) (h1 : z ≠ 1) (h2 : z ≠ 2) (r : V) :
    replace z r (qJ ω) = qJ ω := by
  apply replace_qf_fixed; intro i
  cases i using Fin.cases with
  | zero => simp [slotYWX, Ne.symm h1]
  | succ j => cases j using Fin.cases with
    | zero => simp [slotYWX, Ne.symm h2]
    | succ k => cases k using Fin.cases with
      | zero => simp [slotYWX, Ne.symm h0]
      | succ m => exact m.elim0

/-! ### Free variables: `F_λ` has only `x`, `G_λ` only `y` -/

private theorem lt_negF (p : V) : p < Code.neg p := by simpa [Code.neg] using Code.tag_lt p 1 (by decide)
private theorem lt_andL (p q : V) : p < Code.and p q :=
  (le_pair_left _ _).trans_lt (by simpa [Code.and] using Code.tag_lt ⟪p, q⟫ 2 (by decide))
private theorem lt_andR (p q : V) : q < Code.and p q :=
  (le_pair_right _ _).trans_lt (by simpa [Code.and] using Code.tag_lt ⟪p, q⟫ 2 (by decide))
private theorem lt_allQP (v p : V) : ⟪v, p⟫ < Code.allQ v p := by
  simpa [Code.allQ] using Code.tag_lt ⟪v, p⟫ 3 (by decide)

/-- `G_λ` has at most `y` free, given that the children `F_κ` have at most `x` free. -/
private theorem free_genG_of (ω : Semisentence ℒₒᵣ 1) (l : V)
    (ih : ∀ κ < l, ∀ z r, z ≠ 0 → replace z r (gen ω κ) = gen ω κ) :
    ∀ z r, z ≠ 1 → replace z r (genG ω l) = genG ω l := by
  intro z r hz
  rcases formulaCases l with ⟨t, u, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨v, p, rfl⟩
  · rw [genG_eqn]; exact qE_fixed hz r
  · rw [genG_neg, Code.sub_neg, replace_Uc]
    split_ifs with e
    · rfl
    · have h0 : z ≠ 0 := fun h => e h.symm
      rw [qLNeg_fixed h0 hz, ih p (lt_negF p) z r h0]
  · rw [genG_and, Code.sub_and, replace_Uc, replace_Uc]
    split_ifs with e
    · rfl
    · have h0 : z ≠ 0 := fun h => e h.symm
      rw [qLLeft_fixed h0 hz, qLRight_fixed h0 hz, ih p (lt_andL p q) z r h0,
        ih q (lt_andR p q) z r h0]
  · rw [genG_allQ, replace_Gall]
    split_ifs with e
    · rfl
    · push_neg at e
      have h0 : z ≠ 0 := fun h => e.2 h.symm
      have h2 : z ≠ 2 := fun h => e.1 h.symm
      rw [qJ_fixed ω h0 hz h2, ih _ (lt_allQP v p) z r h0]

/-- **Free variables.** `F_λ` has at most the variable `x = 0` free. -/
theorem free_gen (ω : Semisentence ℒₒᵣ 1) : ∀ l : V, ∀ z r, z ≠ 0 → replace z r (gen ω l) = gen ω l := by
  apply paStrong
  · arith_def
  intro l ih z r hz
  rw [gen_eq, replace_Fw]
  split_ifs with e
  · rfl
  · rw [Code.sub_variableTerm, if_neg (Ne.symm hz), free_genG_of ω l ih z r (fun h => e h.symm)]
    rfl

/-- **Free variables.** `G_λ` has at most the variable `y = 1` free. -/
theorem free_genG (ω : Semisentence ℒₒᵣ 1) (l : V) : ∀ z r, z ≠ 1 → replace z r (genG ω l) = genG ω l :=
  free_genG_of ω l fun κ _ => free_gen ω κ

/-! ### Literal substitution identities -/

/-- `F_λ[t/x] = ∃y (y = t ∧ G_λ(y))`: substitution for the parent's `x` changes only the
initial equation. -/
theorem gen_inst (ω : Semisentence ℒₒᵣ 1) (l t : V) :
    replace 0 t (gen ω l) = exQ 1 (Code.and (eqn (variableTerm 1) t) (genG ω l)) := by
  rw [gen_eq, replace_Fw, if_neg (zero_ne_one' (V := V)).symm, Code.sub_variableTerm, if_pos rfl,
    free_genG ω l 0 t zero_ne_one']

theorem sent_gen_inst (ω : Semisentence ℒₒᵣ 1) (l : V) {t : V} (ht : Code.ClosedTerm t) :
    Sent (replace 0 t (gen ω l)) := by
  rw [gen_inst]
  intro z r
  by_cases e : (1 : V) = z
  · simp [Code.exQ, e]
  · simp only [Code.exQ, Code.sub_neg, Code.sub_allQ, if_neg e, Code.sub_and, Code.sub_eqn,
      Code.sub_variableTerm, ht z r, free_genG ω l z r (fun h => e h.symm)]

/-- `G_λ[r/y]` is a sentence for closed `r`. -/
theorem sent_genG_inst (ω : Semisentence ℒₒᵣ 1) (l : V) {r : V} (hr : Code.ClosedTerm r) :
    Sent (replace 1 r (genG ω l)) := by
  apply (Code.sent_iff_bounded _).mpr
  intro z _
  by_cases e : z = 1
  · subst e; exact Subst.replace_replace_same hr 0 _
  · rw [Subst.replace_comm e (fun _ _ => Code.sub_zero _ _) hr, free_genG ω l z 0 e]

/-- Instance vectors after substituting for `y`. -/
theorem slotYX_inst (r : V) : (fun i => replaceTerm 1 r (slotYX i)) = ![r, variableTerm 0] := by
  funext i
  cases i using Fin.cases with
  | zero => simp [slotYX]
  | succ j => cases j using Fin.cases with
    | zero => simp [slotYX]
    | succ k => exact k.elim0

theorem slotYWX_inst (r : V) :
    (fun i => replaceTerm 1 r (slotYWX i)) = ![r, variableTerm 2, variableTerm 0] := by
  funext i
  cases i using Fin.cases with
  | zero => simp [slotYWX]
  | succ j => cases j using Fin.cases with
    | zero => simp [slotYWX]
    | succ k => cases k using Fin.cases with
      | zero => simp [slotYWX]
      | succ m => exact m.elim0

theorem slotY_inst (r : V) : (fun i => replaceTerm 1 r (slotY i)) = ![r] := by
  funext i
  cases i using Fin.cases with
  | zero => simp [slotY]
  | succ k => exact k.elim0

private theorem one_slot (m : ℕ) : (1 : V) ≠ bname bb m := by
  simpa using bname_ne (V := V) 1 (by decide) m

/-- The quoted graph with `r` in place of `y`. -/
theorem replace_qf_y (r : V) {n : ℕ} (a : Fin n → V) (φ : Semisentence ℒₒᵣ n) :
    replace 1 r (qf bb a φ) = qf bb (fun i => replaceTerm 1 r (a i)) φ :=
  replace_qf_slot bb (one_slot) r a φ

/-- `U_{L,κ}(y)[r/y] = ∃x (L(r,x) ∧ F_κ(x))`: substitution reaches the first argument of
`L` and stops at the child's `∃y` (paper 3, display after the recursion). -/
theorem Uc_inst_y (r : V) (L : Semisentence ℒₒᵣ 2) (F : V) (hF : replace 1 r F = F) :
    replace 1 r (Uc (qf bb slotYX L) F) = Uc (qf bb ![r, variableTerm 0] L) F := by
  rw [replace_Uc, if_neg zero_ne_one', replace_qf_y, slotYX_inst, hF]

theorem Gall_inst_y (ω : Semisentence ℒₒᵣ 1) (r F : V) (hF : replace 1 r F = F) :
    replace 1 r (Gall (qJ ω) F) = Gall (qf bb ![r, variableTerm 2, variableTerm 0] (jDef ω)) F := by
  rw [replace_Gall, if_neg (by push_neg; exact ⟨two_ne_one', zero_ne_one'⟩), qJ, replace_qf_y, slotYWX_inst, hF]

@[simp] theorem genG_neg_inst (ω : Semisentence ℒₒᵣ 1) (p r : V) :
    replace 1 r (genG ω (Code.neg p)) = Code.neg (Uc (qf bb ![r, variableTerm 0] lNegDef) (gen ω p)) := by
  rw [genG_neg, Code.sub_neg, qLNeg, Uc_inst_y r _ _ (free_gen ω p 1 r (zero_ne_one'.symm))]

@[simp] theorem genG_and_inst (ω : Semisentence ℒₒᵣ 1) (p q r : V) :
    replace 1 r (genG ω (Code.and p q)) =
      Code.and (Uc (qf bb ![r, variableTerm 0] lLeftDef) (gen ω p))
        (Uc (qf bb ![r, variableTerm 0] lRightDef) (gen ω q)) := by
  rw [genG_and, Code.sub_and, qLLeft, qLRight, Uc_inst_y r _ _ (free_gen ω p 1 r (zero_ne_one'.symm)),
    Uc_inst_y r _ _ (free_gen ω q 1 r (zero_ne_one'.symm))]

@[simp] theorem genG_tAll_inst (ω : Semisentence ℒₒᵣ 1) (κ r : V) :
    replace 1 r (genG ω (tAll κ)) = Gall (qf bb ![r, variableTerm 2, variableTerm 0] (jDef ω)) (gen ω κ) := by
  rw [genG_tAll, Gall_inst_y ω r _ (free_gen ω κ 1 r (zero_ne_one'.symm))]

@[simp] theorem genG_eqn_inst (ω : Semisentence ℒₒᵣ 1) (t u r : V) :
    replace 1 r (genG ω (Code.eqn t u)) = qf bb ![r] eqDef := by
  rw [genG_eqn, qE, replace_qf_y, slotY_inst]

/-- `U` after substituting `s` for its `x`. -/
theorem Uc_body_inst {r s : V} (hr : Code.ClosedTerm r) (L : Semisentence ℒₒᵣ 2) (F : V) :
    replace 0 s (Code.and (qf bb ![r, variableTerm 0] L) F) = Code.and (qf bb ![r, s] L) (replace 0 s F) := by
  rw [Code.sub_and, replace_qf_slot bb (fun m => by simpa using bname_ne (V := V) 0 (by decide) m)]
  congr 2; funext i
  cases i using Fin.cases with
  | zero => simpa using hr 0 s
  | succ j => cases j using Fin.cases with
    | zero => simp
    | succ k => exact k.elim0

/-- The universal node after substituting `s₁` for `w`. -/
theorem Gall_body_inst_w {r s₁ : V} (hr : Code.ClosedTerm r) (ω : Semisentence ℒₒᵣ 1) (F : V)
    (hF : replace 2 s₁ F = F) :
    replace 2 s₁ (allQ 0 (imp (qf bb ![r, variableTerm 2, variableTerm 0] (jDef ω)) F)) =
      allQ 0 (imp (qf bb ![r, s₁, variableTerm 0] (jDef ω)) F) := by
  have h20 : (0 : V) ≠ 2 := zero_ne_two'
  simp only [Code.sub_allQ, if_neg h20, Code.imp, Sequent.Connectives.imp, Code.conn, Code.sub_neg,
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
theorem Gall_body_inst_x {r s₁ s₂ : V} (hr : Code.ClosedTerm r) (hs : Code.ClosedTerm s₁)
    (ω : Semisentence ℒₒᵣ 1) (F : V) :
    replace 0 s₂ (imp (qf bb ![r, s₁, variableTerm 0] (jDef ω)) F) =
      imp (qf bb ![r, s₁, s₂] (jDef ω)) (replace 0 s₂ F) := by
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

end PropSnd.Witness
