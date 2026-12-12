import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.WitnessVectorDeduction
import PropSnd.NumeralRule.NativeFixedNormalize

namespace PropSnd.NumeralRule.NativeMonoZeroSeed
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic WitnessVectorBase NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
set_option maxHeartbeats 750000

def Z : Semisentence ℒₒᵣ 2 := normalFormula (stage vectorNamedProvability 0)
def CG : Semisentence ℒₒᵣ 3 := normalFormula concatDef.val
def core : Semisentence ℒₒᵣ 3 := ∀' “!Z #3 #0 → !Z #1 #0”
def body : Semisentence ℒₒᵣ 3 := (CG ⇜ ![#0,#2,#1]) ➝ core
def seed : Sentence ℒₒᵣ := ∀' ∀' ∀' body

theorem pa_seed : (𝗣𝗔 : ArithmeticTheory) ⊢ seed := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] seed
  simp [seed,body,core]
  intro K v J hC w hT
  have eC : (fun j => FirstOrder.Semiterm.val (standardModel M) ![J,v,K] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 3),#2,#1] j)) = ![J,K,v] := by
    funext j; fin_cases j <;> rfl
  have eP : (fun j => FirstOrder.Semiterm.val (standardModel M) ![w,J,v,K] Empty.elim
      (![ (#3 : ClosedSemiterm ℒₒᵣ 4),#0] j)) = ![K,w] := by
    funext j; fin_cases j <;> rfl
  have eQ : (fun j => FirstOrder.Semiterm.val (standardModel M) ![w,J,v,K] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 4),#0] j)) = ![J,w] := by
    funext j; fin_cases j <;> rfl
  rw [eC] at hC
  have eq : J = concat K v := concat_defined.iff.mp ((normalFormula_eval _ _).mp hC)
  rw [eP] at hT
  rw [eQ,eq]
  obtain ⟨hw,hb⟩ := (eval_stage vectorNamedProvability 0 K w).mp ((normalFormula_eval _ _).mp hT)
  exact (normalFormula_eval _ _).mpr ((eval_stage vectorNamedProvability 0 _ w).mpr
    ⟨hw,vector_base_append_mono K v w hb⟩)

#print axioms pa_seed
end
end PropSnd.NumeralRule.NativeMonoZeroSeed
