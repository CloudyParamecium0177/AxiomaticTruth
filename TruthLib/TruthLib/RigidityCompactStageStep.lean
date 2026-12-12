import TruthLib.RigidityCompactMacro

namespace TruthLib.RigidityFullReflection.RigidityCompactStages
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TruthLib.RigidityCompactLiteral

attribute [local irreducible] stageOutputs Macro.boundedGraph Macro.compactBoundedGraph quoteGraph
attribute [local irreducible] sigmaTemplate piTemplate

noncomputable def compactFixedCodes : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “q r. !(quoteGraph sigmaTemplate) q ∧ !(quoteGraph piTemplate) r”

noncomputable def compactStepParam : 𝚺ᴬ₀.Semisentence 5 := .mkSigma
  “K z x q r. ∃ s <⁺ x, ∃ p <⁺ x, !pairDef x s p ∧
    ∃ c < K, !provM.compactBoundedGraph K c s p ∧ !stageOutputs K c s p q r z”

attribute [local irreducible] stageStepParam compactStepParam
noncomputable def compactStep : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “K z x. ∃ q < K, ∃ r < K, !compactFixedCodes q r ∧ !compactStepParam K z x q r”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem compactFixedCodes_exact (q r : V) :
    (V ⊧/![q,r] compactFixedCodes.val) ↔ V ⊧/![q,r] stageFixedCodes.val := by
  simp [compactFixedCodes,stageFixedCodes,Semiformula.Evalb,quoteGraph_exact,Sentence.quote_eq_encode,
    numeral_eq_natCast]
  change _ ↔ q = (↑(⌜sigmaTemplate⌝ : ℕ) : V) ∧ r = (↑(⌜piTemplate⌝ : ℕ) : V)
  rw [Sentence.quote_eq_encode_nat,Sentence.quote_eq_encode_nat]

theorem compactStepParam_exact (K z x q r : V) :
    (V ⊧/![K,z,x,q,r] compactStepParam.val) ↔ V ⊧/![K,z,x,q,r] stageStepParam.val := by
  have e (c s p : V) : (V ⊧/![K,c,s,p] provM.compactBoundedGraph.val) ↔
      V ⊧/![K,c,s,p] provM.boundedGraph.val := Macro.compactBoundedGraph_exact _ _ _ _ _
  simp [compactStepParam,stageStepParam,Semiformula.Evalb,e,Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Function.comp_def]

attribute [local irreducible] compactFixedCodes stageFixedCodes

theorem compactStep_exact (K z x : V) :
    (V ⊧/![K,z,x] compactStep.val) ↔ V ⊧/![K,z,x] stageStepBounded.val := by
  simp [compactStep,stageStepBounded,Semiformula.Evalb,compactFixedCodes_exact,compactStepParam_exact,
    Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]

theorem compactStep_sound (K z x : V) (hs : IsSemiformula ℒₒᵣ 1 (π₁ x))
    (hp : IsSemiformula ℒₒᵣ 1 (π₂ x)) (h : V ⊧/![K,z,x] compactStep.val) :
    z = modelStageStep x :=
  stageStepBounded_sound _ _ _ hs hp ((compactStep_exact _ _ _).mp h)

theorem compactStep_complete (x : V) (hs : IsSemiformula ℒₒᵣ 1 (π₁ x))
    (hp : IsSemiformula ℒₒᵣ 1 (π₂ x)) :
    ∃ K : V, V ⊧/![K,modelStageStep x,x] compactStep.val := by
  obtain ⟨K,hK⟩ := stageStepBounded_complete _ hs hp
  exact ⟨K,(compactStep_exact _ _ _).mpr hK⟩

theorem compactStep_mono {K K' z x : V} (h : K ≤ K') (hK : V ⊧/![K,z,x] compactStep.val) :
    V ⊧/![K',z,x] compactStep.val :=
  (compactStep_exact _ _ _).mpr (stageStepBounded_mono h ((compactStep_exact _ _ _).mp hK))

#print axioms compactStep_exact
end
end TruthLib.RigidityFullReflection.RigidityCompactStages
