import TruthLib.Checker.ReplaceVerify

namespace TruthLib.PublicExamples
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Checker.Replace
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem graph_unique_output (g q d : ℕ) (z w : V)
    (a : V ⊧/![z,(g : V),(q : V),(d : V)] graph.val)
    (b : V ⊧/![w,(g : V),(q : V),(d : V)] graph.val) : z = w :=
  ((graph_translate g q d z).mp a).trans ((graph_translate g q d w).mp b).symm

#print axioms Checker.Replace.verify

#print axioms graph_unique_output
end TruthLib.PublicExamples
