import TruthLib.RigidityCompactStepReadout
import TruthLib.RigidityLiteralSlotTemplates

namespace TruthLib.RigidityFullReflection.RigidityCompactStages
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TruthLib.RigidityCompactLiteral

attribute [local irreducible] compactStepParam SlotPlan.graph slotSigmaPlan slotPiPlan sigmaTemplate piTemplate quoteGraph
set_option maxHeartbeats 350000
set_option linter.unusedSectionVars false

noncomputable def slotLiteralStep : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “K z x. ∃ q < K, ∃ r < K, !slotSigmaPlan.graph K q ∧ !slotPiPlan.graph K r ∧ !compactStepParam K z x q r”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem eval_slotLiteralStep (K z x : V) :
    (V ⊧/![K,z,x] slotLiteralStep.val) ↔
      ∃ q < K, ∃ r < K, (V ⊧/![K,q] slotSigmaPlan.graph.val) ∧ (V ⊧/![K,r] slotPiPlan.graph.val) ∧
      V ⊧/![K,z,x,q,r] compactStepParam.val := by
  simp [slotLiteralStep,Semiformula.Evalb,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]

theorem slotLiteralStep_sound (K z x : V) (hs : IsSemiformula ℒₒᵣ 1 (π₁ x))
    (hp : IsSemiformula ℒₒᵣ 1 (π₂ x)) (h : V ⊧/![K,z,x] slotLiteralStep.val) :
    z = modelStageStep x := by
  obtain ⟨q,hq,r,hr,hqs,hrs,he⟩ := (eval_slotLiteralStep K z x).mp h
  exact compactStep_sound _ _ _ hs hp ((eval_compactStep K z x).mpr
    ⟨q,hq,r,hr,(slotSigmaPlan.graph_sound _ _ hqs).trans slotSigmaPlan_value,
        (slotPiPlan.graph_sound _ _ hrs).trans slotPiPlan_value,he⟩)

private theorem compactStepParam_mono {K K' z x q r : V} (h : K ≤ K')
    (hq : q < K) (hr : r < K) (eq : q = (⌜sigmaTemplate⌝ : V)) (er : r = (⌜piTemplate⌝ : V))
    (hK : V ⊧/![K,z,x,q,r] compactStepParam.val) :
    V ⊧/![K',z,x,q,r] compactStepParam.val := by
  have H := compactStep_mono h ((eval_compactStep _ _ _).mpr ⟨q,hq,r,hr,eq,er,hK⟩)
  obtain ⟨a,_,b,_,ha,hb,H'⟩ := (eval_compactStep _ _ _).mp H
  rw [eq.trans ha.symm,er.trans hb.symm]
  exact H'

theorem slotLiteralStep_complete (x : V) (hs : IsSemiformula ℒₒᵣ 1 (π₁ x))
    (hp : IsSemiformula ℒₒᵣ 1 (π₂ x)) :
    ∃ K : V, V ⊧/![K,modelStageStep x,x] slotLiteralStep.val := by
  obtain ⟨K,hK⟩ := compactStep_complete _ hs hp
  obtain ⟨q,hq,r,hr,eq,er,hz⟩ := (eval_compactStep _ _ _).mp hK
  obtain ⟨A,hA⟩ := slotSigmaPlan.graph_complete (V := V)
  obtain ⟨B,hB⟩ := slotPiPlan.graph_complete (V := V)
  let L := max K (max A B)
  have eK : K ≤ L := le_max_left ..
  have eA : A ≤ L := (le_max_left ..).trans (le_max_right ..)
  have eB : B ≤ L := (le_max_right ..).trans (le_max_right ..)
  exact ⟨L,(eval_slotLiteralStep _ _ _).mpr ⟨q,hq.trans_le eK,r,hr.trans_le eK,
    (eq.trans slotSigmaPlan_value.symm) ▸ slotSigmaPlan.graph_mono eA hA,
    (er.trans slotPiPlan_value.symm) ▸ slotPiPlan.graph_mono eB hB,compactStepParam_mono eK hq hr eq er hz⟩⟩

theorem slotLiteralStep_mono {K K' z x : V} (h : K ≤ K') (hK : V ⊧/![K,z,x] slotLiteralStep.val) :
    V ⊧/![K',z,x] slotLiteralStep.val := by
  obtain ⟨q,hq,r,hr,hs,hp,hz⟩ := (eval_slotLiteralStep K z x).mp hK
  exact (eval_slotLiteralStep K' z x).mpr ⟨q,hq.trans_le h,r,hr.trans_le h,slotSigmaPlan.graph_mono h hs,
    slotPiPlan.graph_mono h hp,compactStepParam_mono h hq hr
      ((slotSigmaPlan.graph_sound _ _ hs).trans slotSigmaPlan_value)
      ((slotPiPlan.graph_sound _ _ hp).trans slotPiPlan_value) hz⟩

#print axioms slotLiteralStep_sound
#print axioms slotLiteralStep_complete
end
end TruthLib.RigidityFullReflection.RigidityCompactStages
