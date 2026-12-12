import PropSnd.Five.CorollaryIII

namespace PropSnd.PublicExamples
open LO LO.FirstOrder LO.FirstOrder.Arithmetic

open LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Witness PropSnd.Five
noncomputable section
local instance : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PAInductionRecognizer.paDeltaOne

theorem consistency_no_reg :
    (CT0W5 ωterm ⊢ lift (↑((𝗣𝗔 : Theory ℒₒᵣ).consistent) : Sentence ℒₒᵣ)) ∧
    ¬ ArithmeticallyConservative (CT0W5 ωterm) :=
  ⟨closedTerm_CT0_proves_PA_consistency,
   not_conservative_of_proves_consistency closedTerm_CT0_proves_PA_consistency⟩
end

#print axioms consistency_no_reg
end PropSnd.PublicExamples
