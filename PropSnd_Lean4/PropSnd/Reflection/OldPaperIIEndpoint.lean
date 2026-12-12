import PropSnd.Reflection.OldSequentVector
import PropSnd.Reflection.OldKernelNNF
import PropSnd.Reflection.OldKernelShift
import PropSnd.Reflection.OldKernelEigenvariable
import PropSnd.Reflection.OldKernelExistential
import PropSnd.Reflection.OldPAStandard
import PropSnd.Hilbert.NumeralArithmeticTransfer
import PropSnd.Hilbert.PAAxiomCases

namespace PropSnd.Reflection.OldKernel
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
noncomputable section
open scoped LO.FirstOrder.Arithmetic

local instance : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PAInductionRecognizer.paDeltaOne

/-- Assemble the verified original readout. Only soundness of the internally
recognized induction axioms, not of the rules or of PA proofs, is a premise. -/
theorem kernelPARules_of_induction_valid {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
    {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    (inductionValid : ∀ p, PAInductionRecognizer.Recognizes p → ∀ e, VectorRead T p e) :
    RuleReadout (VectorRead T) (𝗣𝗔 : Theory ℒₒᵣ) where
  verum := vectorRead_verum cl
  neg _ hp := vectorRead_neg cl ind hp
  and _ _ hp hq := vectorRead_and cl hp hq
  or _ _ hp hq := vectorRead_or cl hp hq
  all _ hp := vectorRead_all cl hp
  exs _ _ hp ht e := vectorRead_exs cl ind hp ht e
  shift _ hp := vectorRead_shift hp
  shiftTail _ hp := vectorRead_shiftTail hp
  axiomTrue p hp e := by
    rcases (PAInductionRecognizer.mem_paDeltaOneClass_iff p).mp hp with ⟨φ,hφ,rfl⟩ | h
    · exact (standard_vector_disquotation cl φ e).2 (ModelsTheory.models V hφ)
    · exact inductionValid p h e

end
end PropSnd.Reflection.OldKernel
