import TruthLib.Arithmetic.LocalCoding.Native

namespace TruthLib.PublicExamples
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TruthLib.Arithmetic.PredicateLanguage TruthLib.Arithmetic.BoundedPredicate
open TruthLib.Arithmetic.LocalCoding
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem unique_tables_of_bounded_induction (T : M → Prop)
    (h : letI := expansion T
         M↓[Expanded 1] ⊧* InductionScheme (Expanded 1) ℬ[<,Expanded 1].Closure)
    (b : M) : ∃! d : M, Table T b d :=
  table_unique ((coded_iff_native_induction T).mpr h) b

#print axioms unique_tables_of_bounded_induction
end TruthLib.PublicExamples
