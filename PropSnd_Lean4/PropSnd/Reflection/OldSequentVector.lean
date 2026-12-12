import PropSnd.Reflection.FoundationOddEnvironment
import PropSnd.Reflection.OldSequentConcrete
import PropSnd.Hilbert.PAConsistencyExact

namespace PropSnd.Reflection.OldKernel
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
variable {A : Theory ℒₒᵣ} [A.Δ₁]

/-- Read a Foundation proof sequent by genuine Foundation free-value vectors.
The named compiler uses arbitrary named environments; the projection exists
because Foundation free variables use only odd names. -/
theorem kernelSentence_vector_truth {s : V} {T : V → Prop} (cl : Clauses T)
    (ind : ThetaInduction T) (hs : IsFormulaSet ℒₒᵣ s) :
    T (namedSetSentence kernelDecoder kernelScope s) ↔
      ∀ e, SeqSat (fun p e => Dx (Dof T) (kernelDecoder p) (foundationOddEnv e)) s e := by
  rw [kernelSentence_truth cl ind hs]
  constructor
  · exact fun h e => h (foundationOddEnv e)
  · intro h e
    obtain ⟨p,hp,hread⟩ := h (foundationOddProject (kernelScope s) e)
    refine ⟨p,hp,?_⟩
    apply (dx_foundationOddProject (g := kernelScope s) (hs p hp).isUFormula _).mp hread
    exact mul_le_mul_of_nonneg_right
      (add_le_add_right (lt_of_mem hp).le 1) (zero_le _)

/-- Full trace on the original Foundation checker, with the actual arithmetic
compiler and actual vector readout; local rule and axiom laws remain explicit. -/
theorem kernelProvable_vector_readout {T : V → Prop}
    (ct : (expanded T).toStruc ⊧* CT0) (cl : Clauses T)
    (laws : RuleReadout (fun p e => Dx (Dof T) (kernelDecoder p) (foundationOddEnv e)) A)
    {p : V} (proof : A.Provable p) :
    ∀ e, Dx (Dof T) (kernelDecoder p) (foundationOddEnv e) := by
  have hθ : (expanded T).toStruc ⊧ inductionSentenceRaw thetaB :=
    ct.models_set (Or.inr ⟨⟨4, thetaB⟩, rfl⟩)
  exact provable_readout_of_sequent_sentence ct cl.toAtomBool.atomTrue laws
    (namedSetSentence kernelDecoder kernelScope)
    (fun s hs => kernelSentence_vector_truth cl (thetaInduction_of_modelsRaw hθ) hs) proof

/-- No source-bottom comparison is assumed: decoding Foundation falsum
gives the negation of named (0=0), false in each assignment. -/
theorem no_kernelProvable_bot {T : V → Prop}
    (ct : (expanded T).toStruc ⊧* CT0) (cl : Clauses T)
    (laws : RuleReadout (fun p e => Dx (Dof T) (kernelDecoder p) (foundationOddEnv e)) A) :
    ¬ A.Provable (⌜(⊥ : Sentence ℒₒᵣ)⌝ : V) := by
  intro proof
  have h := kernelProvable_vector_readout ct cl laws proof 0
  change Dx (Dof T) (kernelDecoder (^⊥ : V)) (foundationOddEnv 0) at h
  have cs := Dof_clauses ((wclauses_num_iff T).mpr cl)
  simp [kernelDecoder, Dx_neg cs, Dx_eqn cs] at h

noncomputable section

local instance : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PAInductionRecognizer.paDeltaOne

/-- Remaining obligation for the exact Paper II consistency endpoint:
establish the formula-local readout laws for the arithmetized decoder and PA
axiom recognition. The old proof scan, old PA checker, and bottom readout
are all verified above; the laws are not silently accepted as theorems. -/
theorem CTSnd_not_conservative_checked_of_kernel_rules
    (laws : ∀ (W : Type) [ORingStructure W] [W ⊧ₘ* 𝗣𝗔] (T : W → Prop),
      (expanded T).toStruc ⊧* CT0 →
      RuleReadout (fun p e => Dx (Dof T) (kernelDecoder p) (foundationOddEnv e))
        (𝗣𝗔 : Theory ℒₒᵣ)) :
    ¬ ArithmeticallyConservative CTSnd := by
  apply CTSnd_not_conservative_checked_of_CT0_bot_sound
  intro W _ _ T hct hp
  have cl := extractClauses T (hct.models_set (Cbase_sub_CT0 (Or.inr rfl)))
  exact False.elim (no_kernelProvable_bot hct cl (laws W T hct) hp)

end
end PropSnd.Reflection.OldKernel
