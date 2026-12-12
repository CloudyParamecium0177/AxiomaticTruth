import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.Internal

/-! Literal old-name diagonalization for the internally generated stages. -/
namespace PropSnd.NumeralRule.NativeLobDiagonalSyntax
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness Code

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Variable 2 is the argument. Variable 0 is bound by the enclosing skeleton. -/
def diagGuardSigma : 𝚺₁.Semisentence 2 :=
  .mkSigma “y x. ∃ z, !pairDef z x x ∧
    !(Program.replace (.constant 2) (.num (.snd .arg)) (.fst .arg)).graph y z”

def diagGuard : Semisentence ℒₒᵣ 2 := diagGuardSigma.val

noncomputable def diagBody (base : Semisentence ℒₒᵣ 2) (i K : V) : V :=
  allQ 0 (imp (qf 3 ![variableTerm 0, variableTerm 2] diagGuard)
    (Code.neg (Internal.template base i K)))

noncomputable def diagSentence (base : Semisentence ℒₒᵣ 2) (i K : V) : V :=
  replace 2 (num (diagBody base i K)) (diagBody base i K)

theorem diagBody_replace (base : Semisentence ℒₒᵣ 2) (i K t : V) :
    replace 2 t (diagBody base i K) =
      allQ 0 (imp (qf 3 ![variableTerm 0,t] diagGuard)
        (Code.neg (Internal.template base i K))) := by
  unfold diagBody
  rw [sub_allQ, if_neg (by exact_mod_cast (by decide : (0 : ℕ) ≠ 2)), sub_imp,
    Code.sub_neg, Internal.only_template base K i 2 t (by exact_mod_cast (by decide : (2 : ℕ) ≠ 0)),
    replace_qf_slot 3]
  · congr 3
    funext j
    fin_cases j <;> simp [Code.sub_variableTerm]
  · intro m
    exact_mod_cast (show (2 : ℕ) ≠ 3 + m by omega)

theorem only_diagBody (base : Semisentence ℒₒᵣ 2) (i K : V) :
    Only 2 (diagBody base i K) := by
  intro x r hx
  by_cases hz : x = 0
  · subst x
    simp [diagBody]
  unfold diagBody
  rw [sub_allQ, if_neg (Ne.symm hz), sub_imp, Code.sub_neg, Internal.only_template base K i x r hz]
  congr 2
  apply replace_qf_fixed
  intro j
  fin_cases j <;> simp [Code.sub_variableTerm, Ne.symm hz, Ne.symm hx]

theorem sent_diagSentence (base : Semisentence ℒₒᵣ 2) (i K : V) :
    Sent (diagSentence base i K) := by
  unfold diagSentence
  rw [diagBody_replace]
  apply sent_all
  intro x r hx
  rw [sub_imp, Code.sub_neg, Internal.only_template base K i x r hx]
  congr 1
  apply replace_qf_fixed
  intro j
  fin_cases j <;> simp [Code.sub_variableTerm, Ne.symm hx]

/-- Readout of the exact graph at an arbitrary internal numeral input. -/
theorem diagGuard_exact (v : Fin 2 → V) :
    (V ⊧/v diagGuard) ↔ v 0 = replace 2 (num (v 1)) (v 1) := by
  have h (u : Fin 3 → V) :
      (fun i => FirstOrder.Semiterm.val (standardModel V) u Empty.elim
        (![(#1 : ClosedSemiterm ℒₒᵣ 3),#0] i)) = ![u 1,u 0] := by
    funext i
    fin_cases i <;> rfl
  simp [diagGuard, diagGuardSigma,h, (Program.impl (Program.replace (.constant 2) (.num (.snd .arg)) (.fst .arg)) (V:=V)).spec.iff]

def diagBodyProgram (base : Semisentence ℒₒᵣ 2) : Program :=
  .allQ .zero (.imp
    (qfP 3 ![.varTerm .zero, .varTerm (.constant 2)] diagGuard)
    (.neg (Internal.templateProgram base)))

def diagSentenceProgram (base : Semisentence ℒₒᵣ 2) : Program :=
  .replace (.constant 2) (.num (diagBodyProgram base)) (diagBodyProgram base)

theorem diagBodyProgram_exact (base : Semisentence ℒₒᵣ 2) (i K : V) :
    (diagBodyProgram base).eval ⟪i,K⟫ = diagBody base i K := by
  have h : (fun j : Fin 2 => (![.varTerm .zero, .varTerm (.constant 2)] : Fin 2 → Program) j
      |>.eval (⟪i,K⟫ : V)) = ![variableTerm 0, variableTerm 2] := by
    funext j; fin_cases j <;> simp
  simp [diagBodyProgram, diagBody, Internal.template, eval_qfP, h]

theorem diagSentenceProgram_exact (base : Semisentence ℒₒᵣ 2) (i K : V) :
    (diagSentenceProgram base).eval ⟪i,K⟫ = diagSentence base i K := by
  simp [diagSentenceProgram, diagSentence, diagBodyProgram_exact]

theorem diagSentenceProgram_primrec (base : Semisentence ℒₒᵣ 2) :
    Primrec (Native.run (diagSentenceProgram base)) := Native.run_primrec _

end PropSnd.NumeralRule.NativeLobDiagonalSyntax
