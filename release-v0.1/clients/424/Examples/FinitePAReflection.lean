import PropSnd.NumeralRule.FinitePAReflection

namespace PropSnd.PublicExamples
open LO LO.FirstOrder LO.FirstOrder.Arithmetic

open LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Reflection.OldKernel
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

open PropSnd.NumeralRule.FinitePAProof

/-- The offending list member must itself be a formula. -/
theorem bad_conclusion_source {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    {k p : V} (hp : PropSnd.NumeralRule.FinitePAProof.Provable k p)
    (e : V) (bad : ¬ T (kernelCloseInstance p e)) :
    ∃ a, IsFormula ℒₒᵣ a ∧ Listed k a ∧ ∃ f, ¬ T (kernelCloseInstance a f) := by
  by_contra! h
  exact bad (finite_PA_reflection_of_legal cl ind h hp e)

#print axioms bad_conclusion_source
end PropSnd.PublicExamples
