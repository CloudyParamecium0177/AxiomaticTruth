import PropSnd.Hilbert.PAConsistencyBridge
import PropSnd.Hilbert.PADeltaOne

/-! Connect the Hilbert paper's endpoint to the now verified PA checker.
The remaining premise is internal PA bottom-soundness in CT₀. -/
namespace PropSnd.Hilbert.Object
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic.Object

noncomputable section

local instance : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne

theorem PA_consistency_unprovable_checked : 𝗣𝗔 ⊬ (↑((𝗣𝗔 : Theory ℒₒᵣ).consistent) : Sentence ℒₒᵣ) :=
  consistent_unprovable 𝗣𝗔

theorem CT0_proves_consistency_checked_of_bot_sound
    (hsound : ∀ (W : Type) [ORingStructure W] [W ⊧ₘ* 𝗣𝗔] (T : W → Prop),
      (expanded T).toStruc ⊧* CT0 →
      (𝗣𝗔 : Theory ℒₒᵣ).Provable (⌜(⊥ : Sentence ℒₒᵣ)⌝ : W) → T Reflection.bot) :
    CT0 ⊢ lift (↑((𝗣𝗔 : Theory ℒₒᵣ).consistent) : Sentence ℒₒᵣ) :=
  CT0_proves_consistency_of_bot_sound hsound

theorem CTSnd_not_conservative_checked_of_CT0_bot_sound
    (hsound : ∀ (W : Type) [ORingStructure W] [W ⊧ₘ* 𝗣𝗔] (T : W → Prop),
      (expanded T).toStruc ⊧* CT0 →
      (𝗣𝗔 : Theory ℒₒᵣ).Provable (⌜(⊥ : Sentence ℒₒᵣ)⌝ : W) → T Reflection.bot) :
    ¬ ArithmeticallyConservative CTSnd :=
  CTSnd_not_conservative_of_CT0_bot_sound hsound

end
end PropSnd.Hilbert.Object
