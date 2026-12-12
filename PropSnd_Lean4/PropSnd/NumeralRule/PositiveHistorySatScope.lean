import PropSnd.NumeralRule.PositiveHistorySatReadout
import Mathlib.Tactic.FinCases
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code
open private graphQuote named cst bindSome bindAll from PropSnd.NumeralRule.PositiveHistorySatCompiler
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem fixed_quote (x r : V) {n : ℕ} (a : Fin n → V) (φ : Semisentence ℒₒᵣ n)
    (h : ∀ i, replaceTerm x r (a i)=a i) :
    replace x r (qf 10 a φ) = qf 10 a φ := by
  rw [replace_qf 10 x r _ _ (fun _ _ _ => h)]
  congr 1
  funext i
  exact h i

private theorem fixed_apply (f : Program) (g b : ℕ) (v x r : V)
    (hg : (g:V) ≠ x) (hb : (b:V) ≠ x)
    (hf : x ≠ 0 → x ≠ 1 → replace x r (f.eval v) = f.eval v) :
    replace x r ((applyAssignP f g b).eval v) = (applyAssignP f g b).eval v := by
  rw [applyAssignP_eval']
  by_cases h0 : x = 0
  · subst x
    simp [exQ]
  by_cases h1 : x = 1
  · subst x
    simp [exQ,Ne.symm h0,hg]
  simp [exQ,Ne.symm h0,Ne.symm h1,hg,hb,hf h0 h1]

private theorem quoted_fixedP (x r v : V) {n : ℕ} (a : Fin n → Program)
    (φ : Semisentence ℒₒᵣ n) (h : ∀ i, replaceTerm x r ((a i).eval v)=(a i).eval v) :
    replace x r ((graphQuote a φ).eval v) = (graphQuote a φ).eval v := by
  rw [graphQuote_eval']
  exact fixed_quote x r _ _ h

private theorem fixed_varP (x r v : V) (i : ℕ) (h : (i:V) ≠ x) :
    replaceTerm x r ((named i).eval v)=(named i).eval v := by
  rw [named_eval',sub_variableTerm,if_neg h]

private theorem fixed_eqn (x r a b : V)
    (ha : replaceTerm x r a = a) (hb : replaceTerm x r b = b) :
    replace x r (eqn a b) = eqn a b := by rw [sub_eqn,ha,hb]
private theorem fixed_and (x r a b : V) (ha : replace x r a = a) (hb : replace x r b = b) :
    replace x r (Code.and a b) = Code.and a b := by rw [sub_and,ha,hb]
private theorem fixed_or (x r a b : V) (ha : replace x r a = a) (hb : replace x r b = b) :
    replace x r (Code.or a b) = Code.or a b := by rw [sub_or,ha,hb]
private theorem fixed_neg (x r a : V) (ha : replace x r a = a) :
    replace x r (Code.neg a) = Code.neg a := by rw [Code.sub_neg,ha]
private theorem fixed_ex (x r i a : V) (h : i ≠ x → replace x r a = a) :
    replace x r (exQ i a) = exQ i a := by
  by_cases hi : i=x
  · rw [sub_ex,if_pos hi]
  · rw [sub_ex,if_neg hi,h hi]
private theorem fixed_all (x r i a : V) (h : i ≠ x → replace x r a = a) :
    replace x r (allQ i a) = allQ i a := by
  by_cases hi : i=x
  · rw [sub_allQ,if_pos hi]
  · rw [sub_allQ,if_neg hi,h hi]

private theorem fixed_numP (x r v : V) (p : Program) :
    replaceTerm x r ((Program.num p).eval v) = (Program.num p).eval v := by
  simp

private theorem fixed_zeroP (x r v : V) :
    replaceTerm x r (Program.zero.eval v) = Program.zero.eval v := by simp

local macro "scope_rewrite" : tactic =>
  `(tactic| simp only [satBaseP,satStep,satNegP,satAndP,satAllP,bindSome,bindAll,interp_exQ,interp_allQ,
    interp_conj,Program.disj,interp_neg,cst,Program.eval_constant,Nat.cast_zero,Nat.cast_one])

local macro "fixed_quote_tac" : tactic =>
  `(tactic| (apply quoted_fixedP; intro i; fin_cases i <;>
      simp only [Matrix.cons_val_zero,Matrix.cons_val_succ] <;>
      first | exact fixed_varP _ _ _ _ (by assumption) | exact fixed_numP _ _ _ _ | exact fixed_zeroP _ _ _))

set_option allowUnsafeReducibility true
attribute [local irreducible] Program.eval qf graphQuote named applyAssignP
attribute [local irreducible] Code.neg Code.and Code.exQ Code.allQ
set_option maxHeartbeats 40000 in
private theorem satBase_fixed (x r v : V) (h0 : x ≠ 0) (h1 : x ≠ 1) :
    replace x r (satBaseP.eval v) = satBaseP.eval v := by
  have h0' : ((0:ℕ):V) ≠ x := Ne.symm h0
  have h1' : ((1:ℕ):V) ≠ x  := by simpa using Ne.symm h1
  simp only [satBaseP,interp_conj]
  apply fixed_and <;> fixed_quote_tac

set_option maxHeartbeats 70000 in
set_option linter.unusedSimpArgs false in
private theorem satStep_fixed (d c x r : V) (h0 : x ≠ 0) (h1 : x ≠ 1)
    (hc : replace x r c=c) :
    replace x r (satStep.eval ⟪d,⟪c,0⟫⟫) = satStep.eval ⟪d,⟪c,0⟫⟫ := by
  have h0' : ((0:ℕ):V) ≠ x := Ne.symm h0
  have h1' : ((1:ℕ):V) ≠ x := by simpa using Ne.symm h1
  scope_rewrite
  repeat' first
    | apply fixed_and
    | apply fixed_neg
    | (apply fixed_ex; intro)
    | (apply fixed_all; intro)
  all_goals
    first
    | fixed_quote_tac
    | apply fixed_apply
      · assumption
      · assumption
      · intro _ _
        simpa [Program.acc,Program.eval_arg,Program.eval_fst,Program.eval_snd] using hc


/-- For arbitrary internal depth, neither bound graph variables nor
the recursively compiled formulas introduce additional free names. -/
theorem satCode_scope (x r : V) (h0 : x ≠ 0) (h1 : x ≠ 1) (d : V) :
    replace x r (satCode d) = satCode d := by
  letI : Language.DefinableFunction₁ ℒₒᵣ (satCode (V:=V)) := by
    unfold satCode
    infer_instance
  induction d using paInd with
  | arith => arith_def
  | z => rw [satCode_zero]; exact satBase_fixed x r 0 h0 h1
  | step d ih => rw [satCode_succ]; exact satStep_fixed d (satCode d) x r h0 h1 ih

theorem localSatCode_only (d : V) : Only 0 (localSatCode d) := by
  intro x r h0
  rw [localSatCode_exact']
  apply fixed_and
  · apply fixed_quote
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [Matrix.cons_val_zero,sub_variableTerm,if_neg (Ne.symm h0)]
  · apply fixed_ex
    intro h1
    apply fixed_and
    · apply fixed_eqn
      · rw [sub_variableTerm,if_neg h1]
      · simp
    · exact satCode_scope x r h0 (Ne.symm h1) d

theorem localSatInstance_sent (d w : V) : Sent (localSatInstanceP.eval ⟪d,w⟫) := by
  rw [localSatInstance_exact]
  exact sentInstance (sent_all (localSatCode_only d)) w

end PropSnd.NumeralRule.PositiveHistory
