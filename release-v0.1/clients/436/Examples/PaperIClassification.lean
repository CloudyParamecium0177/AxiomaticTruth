import TruthLib.PaperIClassification

namespace TruthLib.PublicExamples
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open DefinableElements
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem cofinal_of_parameter_free (θ : Semisentence DefLanguage 1)
    (h : ∀ D : M → M → Prop, DefScheme D →
       UTBScheme (fun s => θ.Eval (s := expanded D) ![s] Empty.elim)) :
    CofinalDefinitions M :=
  allDEF_defineUTB_iff_cofinal.mp (fun D d => ⟨0, θ, ![], h D d⟩)

#print axioms cofinal_of_parameter_free
end TruthLib.PublicExamples
