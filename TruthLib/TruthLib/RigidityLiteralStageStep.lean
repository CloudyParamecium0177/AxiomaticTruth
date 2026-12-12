import TruthLib.RigidityCompactStepReadout
import TruthLib.RigidityCompactSSNumsContext

namespace TruthLib.RigidityFullReflection.RigidityCompactStages
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TruthLib.RigidityCompactLiteral

attribute [local irreducible] compactStepParam CodePlan.graph sigmaPlan piPlan sigmaTemplate piTemplate quoteGraph
set_option maxHeartbeats 350000
set_option linter.unusedSectionVars false

noncomputable def literalStep : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “K z x. ∃ q < K, ∃ r < K, !sigmaPlan.graph K q ∧ !piPlan.graph K r ∧ !compactStepParam K z x q r”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem eval_literalStep (K z x : V) :
    (V ⊧/![K,z,x] literalStep.val) ↔
      ∃ q < K, ∃ r < K, (V ⊧/![K,q] sigmaPlan.graph.val) ∧ (V ⊧/![K,r] piPlan.graph.val) ∧
      V ⊧/![K,z,x,q,r] compactStepParam.val := by
  simp [literalStep,Semiformula.Evalb,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]

theorem literalStep_sound (K z x : V) (hs : IsSemiformula ℒₒᵣ 1 (π₁ x))
    (hp : IsSemiformula ℒₒᵣ 1 (π₂ x)) (h : V ⊧/![K,z,x] literalStep.val) :
    z = modelStageStep x := by
  obtain ⟨q,hq,r,hr,hqs,hrs,he⟩ := (eval_literalStep K z x).mp h
  exact compactStep_sound _ _ _ hs hp ((eval_compactStep K z x).mpr
    ⟨q,hq,r,hr,(sigmaPlan.graph_sound _ _ hqs).trans sigmaPlan_value,
        (piPlan.graph_sound _ _ hrs).trans piPlan_value,he⟩)

private theorem compactStepParam_mono {K K' z x q r : V} (h : K ≤ K')
    (hq : q < K) (hr : r < K) (eq : q = (⌜sigmaTemplate⌝ : V)) (er : r = (⌜piTemplate⌝ : V))
    (hK : V ⊧/![K,z,x,q,r] compactStepParam.val) :
    V ⊧/![K',z,x,q,r] compactStepParam.val := by
  have H := compactStep_mono h ((eval_compactStep _ _ _).mpr ⟨q,hq,r,hr,eq,er,hK⟩)
  obtain ⟨a,_,b,_,ha,hb,H'⟩ := (eval_compactStep _ _ _).mp H
  rw [eq.trans ha.symm,er.trans hb.symm]
  exact H'

theorem literalStep_complete (x : V) (hs : IsSemiformula ℒₒᵣ 1 (π₁ x))
    (hp : IsSemiformula ℒₒᵣ 1 (π₂ x)) :
    ∃ K : V, V ⊧/![K,modelStageStep x,x] literalStep.val := by
  obtain ⟨K,hK⟩ := compactStep_complete _ hs hp
  obtain ⟨q,hq,r,hr,eq,er,hz⟩ := (eval_compactStep _ _ _).mp hK
  obtain ⟨A,hA⟩ := sigmaPlan.graph_complete (V := V)
  obtain ⟨B,hB⟩ := piPlan.graph_complete (V := V)
  let L := max K (max A B)
  have eK : K ≤ L := le_max_left ..
  have eA : A ≤ L := (le_max_left ..).trans (le_max_right ..)
  have eB : B ≤ L := (le_max_right ..).trans (le_max_right ..)
  exact ⟨L,(eval_literalStep _ _ _).mpr ⟨q,hq.trans_le eK,r,hr.trans_le eK,
    (eq.trans sigmaPlan_value.symm) ▸ sigmaPlan.graph_mono eA hA,
    (er.trans piPlan_value.symm) ▸ piPlan.graph_mono eB hB,compactStepParam_mono eK hq hr eq er hz⟩⟩

theorem literalStep_mono {K K' z x : V} (h : K ≤ K') (hK : V ⊧/![K,z,x] literalStep.val) :
    V ⊧/![K',z,x] literalStep.val := by
  obtain ⟨q,hq,r,hr,hs,hp,hz⟩ := (eval_literalStep K z x).mp hK
  exact (eval_literalStep K' z x).mpr ⟨q,hq.trans_le h,r,hr.trans_le h,sigmaPlan.graph_mono h hs,
    piPlan.graph_mono h hp,compactStepParam_mono h hq hr
      ((sigmaPlan.graph_sound _ _ hs).trans sigmaPlan_value)
      ((piPlan.graph_sound _ _ hp).trans piPlan_value) hz⟩

#print axioms literalStep_sound
#print axioms literalStep_complete
end
end TruthLib.RigidityFullReflection.RigidityCompactStages
