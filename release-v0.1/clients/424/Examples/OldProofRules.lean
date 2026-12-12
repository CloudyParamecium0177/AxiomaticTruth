import PropSnd.Reflection.OldProofRules

namespace PropSnd.PublicExamples
open LO LO.FirstOrder LO.FirstOrder.Arithmetic

open LO.FirstOrder.Arithmetic.Bootstrapping PropSnd.Reflection.OldKernel
open scoped LO.FirstOrder.Arithmetic
variable {M : Type} [ORingStructure M] [M ⊧ₘ* 𝗜𝚺₁]

/-- Local argument only; no induction on the external relation R. -/
theorem failing_step_has_failing_predecessor {R : M → M → Prop} {X D : M → Prop}
    (laws : LogicalReadout R)
    (leaf : ∀ p, IsFormula ℒₒᵣ p → X p → ∀ e, R p e)
    (step : ∀ {i}, D i → RuleStep X D i)
    {d : M} (hd : D d) (e : M) (bad : ¬ SeqSat R (fstIdx d) e) :
    ∃ j < d, D j ∧ ∃ a, ¬ SeqSat R (fstIdx j) a := by
  by_contra! h
  exact bad (readout_progress_of_step laws leaf step hd h e)

#print axioms failing_step_has_failing_predecessor
end PropSnd.PublicExamples
