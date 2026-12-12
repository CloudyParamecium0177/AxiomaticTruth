import PropSnd.Reflection.FoundationFormulaScope
import PropSnd.Reflection.OldSequentSentence

namespace PropSnd.Reflection.OldKernel
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open Code (zeroEq)
open HierarchySymbol
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
variable {A : Theory ℒₒᵣ} [A.Δ₁]

noncomputable def kernelDecoder (p : V) : V := foundationEnvFormula 0 p

instance : 𝚺₁-Function₁ (kernelDecoder : V → V) := by
  unfold kernelDecoder
  letI : 𝚺₁-Function₂ (foundationEnvFormula : V → V → V) := foundationEnvFormula_definable
  exact DefinableFunction₂.comp (F := foundationEnvFormula)
    (DefinableFunction.const (0 : V)) (DefinableFunction.var 0)

def kernelScope (s : V) : V := (s+1)*4

instance : 𝚺₁-Function₁ (kernelScope : V → V) := by
  unfold kernelScope
  definability

private theorem kernel_scope {s : V} (hs : IsFormulaSet ℒₒᵣ s) :
    ∀ p ∈ s, ∀ x r, kernelScope s ≤ x →
      Code.replace x r (kernelDecoder p) = kernelDecoder p := by
  intro p hp
  apply foundationEnvFormula_scope (hs p hp).isUFormula
  exact mul_le_mul_of_nonneg_right
    (add_le_add_right (lt_of_mem hp).le 1) (zero_le _)

theorem kernelSentence_truth {s : V} {T : V → Prop} (cl : Clauses T)
    (ind : ThetaInduction T) (hs : IsFormulaSet ℒₒᵣ s) :
    T (namedSetSentence kernelDecoder kernelScope s) ↔
      ∀ e, SeqSat (fun p e => Dx (Dof T) (kernelDecoder p) e) s e :=
  namedSetSentence_truth cl ind kernelDecoder kernelScope s (kernel_scope hs)

/-- The actual old checker and actual compiler suffice for reflection
conditional on formula-local rules and axiom readout. No derivation-level
soundness or trace assumptions remain. -/
theorem kernelProvable_readout {T : V → Prop}
    (ct : (expanded T).toStruc ⊧* CT0) (cl : Clauses T)
    (laws : RuleReadout (fun p e => Dx (Dof T) (kernelDecoder p) e) A)
    {p : V} (proof : A.Provable p) :
    ∀ e, Dx (Dof T) (kernelDecoder p) e := by
  have hθ : (expanded T).toStruc ⊧ inductionSentenceRaw thetaB :=
    ct.models_set (Or.inr ⟨⟨4, thetaB⟩, rfl⟩)
  exact provable_readout_of_sequent_sentence ct cl.toAtomBool.atomTrue laws
    (namedSetSentence kernelDecoder kernelScope)
    (fun s hs => kernelSentence_truth cl (thetaInduction_of_modelsRaw hθ) hs) proof

end PropSnd.Reflection.OldKernel
