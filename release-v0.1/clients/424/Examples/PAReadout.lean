import PropSnd.Reflection.PAReadout

namespace PropSnd.PublicExamples
open LO LO.FirstOrder LO.FirstOrder.Arithmetic

open LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Reflection.OldKernel
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

noncomputable section
local instance : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PAInductionRecognizer.paDeltaOne

theorem one_bad_assignment {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0) {p : V}
    (h : ∃ e : V, ¬ T (kernelCloseInstance p e)) :
    ¬ (𝗣𝗔 : Theory ℒₒᵣ).Provable p := by
  obtain ⟨e,bad⟩ := h
  exact fun hp => bad (PA_global_reflection_old_codes ct hp e)
end

#print axioms one_bad_assignment
end PropSnd.PublicExamples
