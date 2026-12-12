import Foundation.FirstOrder.Incompleteness.Second

/-! The PA consistency sentence used on the modern Foundation track. Its
presentation of the PA axioms is supplied by Foundation's Δ₁ instance. -/
namespace TruthLib
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

theorem PA_unprovable_consistency : 𝗣𝗔 ⊬ 𝗣𝗔.consistent.val :=
  consistent_unprovable 𝗣𝗔

/-- The arithmetic starting model used in paper I's nonprime example. -/
theorem exists_PA_model_of_inconsistency :
    ∃ (M : Type) (_ : ORingStructure M) (_ : M↓[ℒₒᵣ] ⊧* 𝗣𝗔),
      M↓[ℒₒᵣ] ⊧ ∼𝗣𝗔.consistent.val := by
  by_contra! h
  apply PA_unprovable_consistency
  apply Arithmetic.complete.{0}
  intro M _ _
  simpa [models_iff] using h M _ inferInstance

end TruthLib
