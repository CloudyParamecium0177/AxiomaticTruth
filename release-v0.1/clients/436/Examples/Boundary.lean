import TruthLib.Checker.Boundary

namespace TruthLib.PublicExamples
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping Checker.Legacy
variable (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem checkers_unequal :
    ¬ ∀ d p : V, Proof pa d p → Proof 𝗣𝗔 d p := by
  obtain ⟨y,n⟩ := same_number_fails V
  exact fun h => n (h _ _ y)

#print axioms checkers_unequal
end TruthLib.PublicExamples
