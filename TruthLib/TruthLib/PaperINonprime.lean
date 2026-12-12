import TruthLib.DefinableElements
import TruthLib.NonprimeCofinalExample

/-! The nonprime example of *Definable Elements and Uniform Truth*.
The entire model construction and its UTB consequence live in one
Foundation 4.36 environment. -/
namespace TruthLib.DefinableElements
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open TruthLib.Nonprime
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- The paper's corollary: a PA model that is not prime in its complete
theory, yet has the uniform no-parameter UTB definition in every DEF
expansion. Nonprimeness is witnessed by an elementary-equivalent model
into which no elementary embedding exists. -/
theorem exists_nonprime_model_allDEF_defineUTB :
    ∃ (M : Type) (_ : ORingStructure M) (_ : M↓[ℒₒᵣ] ⊧* 𝗣𝗔),
      (∃ (K : Type) (_ : ORingStructure K), (M ≡ₑ[ℒₒᵣ] K) ∧
        IsEmpty (M ≼ₑ[ℒₒᵣ] K)) ∧
      ∀ D : M → M → Prop, DefScheme D →
        UTBScheme (fun s => (toUnary usbFormula).Eval (s := expanded D) ![s] Empty.elim) := by
  obtain ⟨M, _, _, hnp, hcof⟩ := exists_nonprime_with_cofinal_definables
  exact ⟨M, inferInstance, inferInstance, hnp, fun D hD => cofinal_defines_UTB D hD hcof⟩

end TruthLib.DefinableElements
