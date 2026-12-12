import Mathlib.Tactic.FinCases
import PropSnd.Reflection.PAReadout
import PropSnd.Witness.SatInterp

namespace PropSnd.Reflection.OldKernel
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open private eval_lift eval_tr from PropSnd.Arithmetic.Theory

noncomputable section
local instance : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PAInductionRecognizer.paDeltaOne

private def kernelGroundP : Program :=
  .call closeP (.pair .arg (.call restrFvlP (.pair .zero .arg)))

/-- Arithmetic graph of the original decoded sentence closed at the
zero environment. Its source is the actual Foundation PA proof code. -/
def kernelGroundGraph : Semisentence ℒₒᵣ 2 :=
  “z p. ∃ f, !foundationEnvFormulaGraph.val f 0 p ∧ !kernelGroundP.graph.val z f”

private theorem kernelGroundGraph_eval {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
    (z p : V) :
    Semiformula.Evalbm V ![z,p] kernelGroundGraph ↔
      z = close (kernelDecoder p) (PropSnd.Witness.restr 0 (fvl (kernelDecoder p))) := by
  have h (f : V) :
      Semiformula.Evalbm V ![z,f] kernelGroundP.graph.val ↔
        z = close f (PropSnd.Witness.restr 0 (fvl f)) := by
    rw [(Program.impl (V := V) kernelGroundP).spec.iff]
    simp [kernelGroundP]
  simp [kernelGroundGraph, kernelDecoder, foundationEnvFormula_defined.iff]
  have hv (f : V) : (fun i : Fin 2 =>
      FirstOrder.Semiterm.val (standardModel V) ![f,z,p] Empty.elim (![#1,#0] i)) = ![z,f] := by
    funext i
    fin_cases i <;> simp
  rw [hv]
  exact h _

/-- The single truth-language global reflection sentence for the
actual source PA proof predicate and verified old-code translation. -/
def kernelPAReflection : Sentence L :=
  “∀ p, !(lift (𝗣𝗔 : Theory ℒₒᵣ).provable.val) p →
    ∃ z, !(lift kernelGroundGraph) z p ∧ !tr z”

theorem models_kernelPAReflection {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
    (T : V → Prop) :
    (expanded T).toStruc ⊧ kernelPAReflection ↔
      ∀ p : V, (𝗣𝗔 : Theory ℒₒᵣ).Provable p →
        T (close (kernelDecoder p) (PropSnd.Witness.restr 0 (fvl (kernelDecoder p)))) := by
  have pv (p : V) :
      Semiformula.Evalbm V ![p] (𝗣𝗔 : Theory ℒₒᵣ).provable.val ↔ (𝗣𝗔 : Theory ℒₒᵣ).Provable p :=
    (Theory.Provable.defined (T := (𝗣𝗔 : Theory ℒₒᵣ))).iff
  simp [models_iff, kernelPAReflection, eval_lift, eval_tr, pv]
  have hv (z p : V) : (fun i : Fin 2 =>
      FirstOrder.Semiterm.val (expanded T) ![z,p] Empty.elim (![#0,#1] i)) = ![z,p] := by
    funext i
    fin_cases i <;> simp
  simp [hv, kernelGroundGraph_eval]

/-- The global reflection statement is an actual sentence of the old
truth language, not merely a metalanguage property of models. -/
theorem CT0_proves_PA_global_reflection :
    CT0 ⊢ kernelPAReflection := by
  apply proveIn Cbase_sub_CT0
  intro W _ _ T cl ct
  apply (models_kernelPAReflection T).2
  intro p hp
  have h := PA_global_reflection_old_codes ct hp 0
  have zeroEnvironment : foundationOddEnv (0 : W) = 0 := by
    simp [foundationOddEnv, zipEnv]
  simpa only [kernelCloseInstance, zeroEnvironment] using h

theorem CT0_proves_consistency_checked :
    CT0 ⊢ lift (↑((𝗣𝗔 : Theory ℒₒᵣ).consistent) : Sentence ℒₒᵣ) := by
  apply CT0_proves_consistency_checked_of_bot_sound
  intro W _ _ T ct hp
  have cl := extractClauses T (ct.models_set (Cbase_sub_CT0 (Or.inr rfl)))
  exact False.elim (no_kernelProvable_bot ct cl (PA_vector_rules cl (theta_of_CT0 ct)) hp)

/-- Paper II, Theorem 1: the exact untyped full-numeral theory proves
the consistency sentence for the same internal PA proof predicate. -/
theorem CSnd_proves_PA_consistency :
    CSnd ⊢ lift (↑((𝗣𝗔 : Theory ℒₒᵣ).consistent) : Sentence ℒₒᵣ) :=
  CSnd_proves_arithmetic_of_CT0 _ CT0_proves_consistency_checked

theorem CSnd_not_arithmetically_conservative : ¬ ArithmeticallyConservative CSnd :=
  not_conservative_of_proves_consistency CSnd_proves_PA_consistency

theorem CTSnd_proves_PA_consistency :
    CTSnd ⊢ lift (↑((𝗣𝗔 : Theory ℒₒᵣ).consistent) : Sentence ℒₒᵣ) :=
  CTSnd_proves_consistency_of_CT0_proves_consistency CT0_proves_consistency_checked

theorem CSndNV_proves_PA_consistency :
    CSndNV ⊢ lift (↑((𝗣𝗔 : Theory ℒₒᵣ).consistent) : Sentence ℒₒᵣ) :=
  CSndNV_proves_arithmetic_of_CT0 _ CT0_proves_consistency_checked

end
end PropSnd.Reflection.OldKernel
