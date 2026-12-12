import PropSnd.Reflection.PaperIIGlobalReflection

namespace PropSnd.PublicExamples
open LO LO.FirstOrder LO.FirstOrder.Arithmetic

open PropSnd.Arithmetic.Object PropSnd.Hilbert.Object PropSnd.Reflection.OldKernel

theorem reflect_and_separate :
    (CT0 ⊢ kernelPAReflection) ∧ ¬ ArithmeticallyConservative CSnd :=
  ⟨CT0_proves_PA_global_reflection, CSnd_not_arithmetically_conservative⟩

#print axioms PropSnd.Reflection.OldKernel.CT0_proves_consistency_checked

#print axioms reflect_and_separate
end PropSnd.PublicExamples
