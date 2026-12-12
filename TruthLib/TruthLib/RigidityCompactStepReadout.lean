import TruthLib.RigidityCompactStageStep

namespace TruthLib.RigidityFullReflection.RigidityCompactStages
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TruthLib.RigidityCompactLiteral

attribute [local irreducible] compactStepParam sigmaTemplate piTemplate quoteGraph

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem eval_compactStep (K z x : V) :
    (V ⊧/![K,z,x] compactStep.val) ↔
      ∃ q < K, ∃ r < K, q = (⌜sigmaTemplate⌝ : V) ∧ r = (⌜piTemplate⌝ : V) ∧
      V ⊧/![K,z,x,q,r] compactStepParam.val := by
  have hFixed (q r : V) : (Semiformula.Eval ![q,r] Empty.elim compactFixedCodes.val) ↔
      q = (⌜sigmaTemplate⌝ : V) ∧ r = (⌜piTemplate⌝ : V) := by
    simp [compactFixedCodes,quoteGraph_exact]
  simp [compactStep,Semiformula.Evalb,Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,hFixed,and_assoc]


end TruthLib.RigidityFullReflection.RigidityCompactStages
