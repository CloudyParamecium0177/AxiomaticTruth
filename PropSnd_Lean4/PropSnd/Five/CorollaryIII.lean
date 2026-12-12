import PropSnd.Five.Object
import PropSnd.Reflection.PaperIIGlobalReflection

namespace PropSnd.Five
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness

noncomputable section
local instance : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PAInductionRecognizer.paDeltaOne

/-- Paper III, Corollary 3: the actual five-symbol theory, for either
witness convention and independently with or without REG, proves the
consistency sentence for the exact PA proof predicate from Paper II. -/
theorem corollary3_proves_PA_consistency {ω : Semisentence ℒₒᵣ 1}
    (hω : ω ∈ numTerm) (regular : Bool) :
    CT0W5r ω regular ⊢ lift (↑((𝗣𝗔 : Theory ℒₒᵣ).consistent) : Sentence ℒₒᵣ) := by
  have hnum : ωnum ∈ numTerm := by simp [numTerm]
  let σ : Sentence ℒₒᵣ := ↑((𝗣𝗔 : Theory ℒₒᵣ).consistent)
  have h : CT0 ⊢ lift σ := PropSnd.Reflection.OldKernel.CT0_proves_consistency_checked
  have h' : CT0Wr ωnum false ⊢ lift σ := (CT0W_num_iff (lift σ)).mpr h
  have h'' : CT0W5r ωnum false ⊢ lift σ :=
    (CT0W5r_iff_CT0Wr (witnessClassAx_of_numTerm hnum).1 false σ).mpr h'
  exact (corollary_five hnum hω false regular σ).mp h''

/-- In particular, the ordinary closed-term CT₀, without REG, proves Con(PA). -/
theorem closedTerm_CT0_proves_PA_consistency :
    CT0W5 ωterm ⊢ lift (↑((𝗣𝗔 : Theory ℒₒᵣ).consistent) : Sentence ℒₒᵣ) :=
  corollary3_proves_PA_consistency (ω := ωterm) (by simp [numTerm]) false

theorem corollary3_not_arithmetically_conservative {ω : Semisentence ℒₒᵣ 1}
    (hω : ω ∈ numTerm) (regular : Bool) :
    ¬ ArithmeticallyConservative (CT0W5r ω regular) :=
  not_conservative_of_proves_consistency (corollary3_proves_PA_consistency hω regular)

theorem closedTerm_CT0_not_arithmetically_conservative :
    ¬ ArithmeticallyConservative (CT0W5 ωterm) :=
  not_conservative_of_proves_consistency closedTerm_CT0_proves_PA_consistency

end
end PropSnd.Five
