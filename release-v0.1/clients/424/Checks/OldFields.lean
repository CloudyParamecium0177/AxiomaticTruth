import PropSnd.Reflection.OldProofRules
/- The nine original fields, copied verbatim apart from the structure name.
This is a proposition equivalence, not a promise of a positional API. -/
namespace IndependentR4.OldFields
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open scoped LO.FirstOrder.Arithmetic
open PropSnd.Reflection.OldKernel
variable {M : Type} [ORingStructure M] [M ⊧ₘ* 𝗜𝚺₁]

structure FlatReadout (R : M → M → Prop) (A : Theory ℒₒᵣ) [A.Δ₁] : Prop where
  verum : ∀ e, R (^⊤ : M) e
  neg : ∀ p, IsFormula ℒₒᵣ p → ∀ e, (R (neg ℒₒᵣ p) e ↔ ¬R p e)
  and : ∀ p q, IsFormula ℒₒᵣ p → IsFormula ℒₒᵣ q → ∀ e, (R (p ^⋏ q) e ↔ R p e ∧ R q e)
  or : ∀ p q, IsFormula ℒₒᵣ p → IsFormula ℒₒᵣ q → ∀ e, (R (p ^⋎ q) e ↔ R p e ∨ R q e)
  all : ∀ p, IsSemiformula ℒₒᵣ 1 p → ∀ e,
    (R (^∀ p) e ↔ ∀ a, R (free ℒₒᵣ p) (a ∷ e))
  exs : ∀ p t, IsSemiformula ℒₒᵣ 1 p → IsTerm ℒₒᵣ t → ∀ e,
    R (substs1 ℒₒᵣ t p) e → R (^∃ p) e
  shift : ∀ p, IsFormula ℒₒᵣ p → ∀ a e,
    (R (Bootstrapping.shift ℒₒᵣ p) (a ∷ e) ↔ R p e)
  shiftTail : ∀ p, IsFormula ℒₒᵣ p → ∀ e,
    (R (Bootstrapping.shift ℒₒᵣ p) e ↔ R p (sndIdx e))
  axiomTrue : ∀ p ∈ A.Δ₁Class, ∀ e, R p e


theorem laws (R : M → M → Prop) (A : Theory ℒₒᵣ) [A.Δ₁] :
    FlatReadout R A ↔ RuleReadout R A :=
  ⟨fun h => ⟨⟨h.verum,h.neg,h.and,h.or,h.all,h.exs,h.shift,h.shiftTail⟩,h.axiomTrue⟩,
   fun h => ⟨h.verum,h.neg,h.and,h.or,h.all,h.exs,h.shift,h.shiftTail,h.axiomTrue⟩⟩

#print axioms laws
end IndependentR4.OldFields
