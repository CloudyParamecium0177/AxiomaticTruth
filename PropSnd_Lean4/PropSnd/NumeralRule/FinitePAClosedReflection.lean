import PropSnd.NumeralRule.FinitePremiseClosed
import PropSnd.NumeralRule.FinitePAReflection

/-! Reflection for actual finite collections of structurally closed
Foundation sentences. The decoded closed output is literally independent
of the arbitrary reading environment, before truth enters the conclusion. -/
namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert.Object
open PropSnd.Reflection PropSnd.Reflection.OldKernel PropSnd.Witness
open PropSnd.NumeralRule.FoundationFreeNames
open scoped LO.FirstOrder.Arithmetic
open private closeShift_eq from PropSnd.Reflection.OldKernelShift
open private oddNames from PropSnd.Reflection.FoundationOddEnvironment
noncomputable section
local instance paDeltaClosedReflection : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private instance kernelCloseInstance_env_def (p : V) :
    Language.DefinableFunction₁ ℒₒᵣ (kernelCloseInstance p) := by
  haveI : Language.DefinableFunction₁ ℒₒᵣ (foundationOddEnv (V:=V)) := by
    unfold foundationOddEnv oddNames
    arith_def
  unfold kernelCloseInstance
  arith_def

theorem kernelCloseInstance_constant {p : V} (hp : ClosedFormula p) (e : V) :
    kernelCloseInstance p e = kernelCloseInstance p 0 := by
  have hstep (e : V) : kernelCloseInstance p e = kernelCloseInstance p (sndIdx e) := by
    have h := closeShift_eq (e:=e) hp.1
    change kernelCloseInstance (shift ℒₒᵣ p) e = kernelCloseInstance p (sndIdx e) at h
    rwa [shift_eq_of_flag_zero hp.1.isUFormula hp.2] at h
  have h (n : V) : ∀ j < n, kernelCloseInstance p j = kernelCloseInstance p 0 := by
    induction n using paInd
    · apply Language.Definable.all
      apply Language.Definable.imp (by arith_def)
      haveI hh : (ℒₒᵣ : Language).DefinableRel (Function.Graph (kernelCloseInstance p : V → V)) := inferInstance
      have hg : (ℒₒᵣ : Language).Definable
          (fun v : Fin 2 → V => kernelCloseInstance p 0 = kernelCloseInstance p (v 0)) :=
        Language.DefinableRel.comp
          (P := Function.Graph (kernelCloseInstance p : V → V))
          (Language.DefinableFunction.const _) (Language.DefinableFunction.projection 0)
      exact hg.of_iff (fun _ => eq_comm)
    case z =>
      intro j hj
      exact False.elim ((not_lt_of_ge (zero_le j)) hj)
    case step n ih =>
      intro j hj
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with hlt|rfl
      · exact ih _ hlt
      · by_cases hn : j=0
        · simp [hn]
        · rw [hstep]
          exact ih _ ((show sndIdx j ≤ j-1 by simp [sndIdx]).trans_lt
            (pred_lt_self_of_pos (pos_iff_ne_zero.mpr hn)))
  exact h (e+1) e (lt_add_one e)

theorem finite_PA_closed_reflection {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0)
    {K w : V} (hK : ClosedAxiomList K)
    (extra : ∀ a, Listed K a → T (kernelCloseInstance a 0))
    (hp : Provable K w) : T (kernelCloseInstance w 0) := by
  apply finite_PA_global_reflection ct _ hp
  intro a ha e
  obtain ⟨_,j,hj,he⟩ := ha
  have hcl : ClosedFormula a := he.symm ▸ hK.2 j hj
  rw [kernelCloseInstance_constant hcl]
  exact extra a ⟨hK.1,j,hj,he⟩

end
end PropSnd.NumeralRule.FinitePAProof
