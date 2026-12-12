import TruthLib.Checker.FiniteTransfer

namespace TruthLib.PublicExamples
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Checker
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem no_same_list_derivation (k s : V) :
    (¬Checker.Finite.Derivable 𝗣𝗔 k s) ↔ (¬Checker.Finite.Derivable Legacy.pa k s) :=
  not_congr (Checker.Finite.same_list_derivable_iff k s).symm

#print axioms no_same_list_derivation
end TruthLib.PublicExamples
