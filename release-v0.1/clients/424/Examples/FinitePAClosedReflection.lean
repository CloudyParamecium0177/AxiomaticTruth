import PropSnd.NumeralRule.FinitePAClosedReflection

namespace PropSnd.PublicExamples
open LO LO.FirstOrder LO.FirstOrder.Arithmetic

open LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Reflection.OldKernel
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

open PropSnd.NumeralRule.FinitePAProof PropSnd.NumeralRule.FoundationFreeNames

theorem closed_conclusion_every_assignment {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0)
    {K w : V} (hK : ClosedAxiomList K) (hw : ClosedFormula w)
    (extra : ∀ a, Listed K a → T (kernelCloseInstance a 0))
    (hp : PropSnd.NumeralRule.FinitePAProof.Provable K w) (e : V) :
    T (kernelCloseInstance w e) := by
  rw [kernelCloseInstance_constant hw e]
  exact finite_PA_closed_reflection ct hK extra hp

#print axioms closed_conclusion_every_assignment
end PropSnd.PublicExamples
