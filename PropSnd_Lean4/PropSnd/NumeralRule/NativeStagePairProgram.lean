import PropSnd.NumeralRule.Interpretation
import PropSnd.Witness.FixedFormula
import Mathlib.Tactic.FinCases

/-! Simultaneously emit open and closed numeral-rule formulas, without invoking
the general old replacement evaluator in this graph. Keep the untouched open
previous block under its literal binder in the closed successor formula. -/
namespace PropSnd.NumeralRule.NativeStagePair
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 3500

open private closedCritical body query replace_qf_zero map₂ from PropSnd.NumeralRule.Interpretation

def closedTail (base : Semisentence ℒₒᵣ 2) (K w b : V) : V :=
  exQ 1 (Code.and (qf 3 ![num K, num w, variableTerm 1] (Internal.terminal base))
    (allQ 0 (imp (qf 3 ![variableTerm 1, variableTerm 0] Internal.inRange) b)))

theorem literal_sub_critical (base : Semisentence ℒₒᵣ 2) (K w b : V) :
    replace 0 (num w) (Internal.critical base K b) = closedTail base K w b := by
  exact closedCritical base K w b

theorem literal_at_zero (base : Semisentence ℒₒᵣ 2) (K w : V) :
    Internal.atCode base 0 K w = qf 3 ![num K,num w] (stage base 0) := by
  rw [Internal.atCode, Internal.template_zero, replace_qf_zero, map₂, sub_num,
    sub_variableTerm, if_pos rfl]

theorem literal_at_succ (base : Semisentence ℒₒᵣ 2) (i K w : V) :
    Internal.atCode base (i+1) K w =
      Code.or (Internal.atCode base i K w) (closedTail base K w (Internal.template base i K)) := by
  unfold Internal.atCode
  rw [Internal.template_succ, sub_or,literal_sub_critical]

private def seed (base : Semisentence ℒₒᵣ 2) : Program :=
  let K := .fst .arg
  let w := .snd .arg
  .pair (qfP 3 ![.num K,.varTerm .zero] (stage base 0)) (qfP 3 ![.num K,.num w] (stage base 0))

private def step (base : Semisentence ℒₒᵣ 2) : Program :=
  let K := .fst Program.par
  let w := .snd Program.par
  let b := .fst Program.acc
  let c := .snd Program.acc
  let h := .allQ .zero (.imp (qfP 3 ![.varTerm .one,.varTerm .zero] Internal.inRange) b)
  let a₀ := qfP 3 ![.num K,.varTerm .zero,.varTerm .one] (Internal.terminal base)
  let a₁ := qfP 3 ![.num K,.num w,.varTerm .one] (Internal.terminal base)
  .pair (.disj b (.exQ .one (.conj a₀ h))) (.disj c (.exQ .one (.conj a₁ h)))

def stagePairP (base : Semisentence ℒₒᵣ 2) : Program := .recN (seed base) (step base)

private theorem evalVec₂ (p q : Program) (x : V) :
    (fun j : Fin 2 => (![p,q] j).eval x) = ![p.eval x,q.eval x] := by
  funext j
  fin_cases j <;> rfl

private theorem evalVec₃ (p q r : Program) (x : V) :
    (fun j : Fin 3 => (![p,q,r] j).eval x) = ![p.eval x,q.eval x,r.eval x] := by
  funext j
  fin_cases j <;> rfl

theorem stagePair_exact (base : Semisentence ℒₒᵣ 2) (i K w : V) :
    (stagePairP base).eval ⟪i,K,w⟫ = ⟪Internal.template base i K, Internal.atCode base i K w⟫ := by
  induction i using paInd
  · unfold Internal.atCode Internal.template
    arith_def
  case z =>
    rw [Internal.template_zero,literal_at_zero]
    simp [stagePairP, seed,eval_qfP,evalVec₂]
  case step i ih =>
    have he : (stagePairP base).eval ⟪i+1,K,w⟫ =
        (step base).eval ⟪i, (stagePairP base).eval ⟪i,K,w⟫, K, w⟫ := by
      unfold stagePairP
      rw [Program.eval_rec_succ]
    rw [he,ih,Internal.template_succ,literal_at_succ]
    simp [step,Program.par,Program.acc,eval_qfP,evalVec₂,evalVec₃,Internal.critical,closedTail]

end
end PropSnd.NumeralRule.NativeStagePair
