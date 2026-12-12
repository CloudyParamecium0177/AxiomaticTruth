import PropSnd.Hilbert.Reflection
import PropSnd.Hilbert.Object
import Foundation.FirstOrder.Incompleteness.Second

/-! The final syntactic step for the numeral soundness theorem. This uses
the exact PA proof predicate used to define Foundation's consistency
sentence. The paper's formula coding is applied only to its contradiction. -/
namespace PropSnd.Hilbert.Object
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Object
open Code
private theorem not_truth_bot {W : Type} [ORingStructure W] [W ⊧ₘ* 𝗣𝗔]
    {T : W → Prop} (cl : Clauses T) : ¬T Reflection.bot := by
  intro h
  obtain ⟨hy, hn⟩ := (cl.and _ _ sentZeroEq (sentNeg _ sentZeroEq)).mp h
  exact ((cl.neg _ sentZeroEq).mp hn) hy

-- The pinned old Foundation leaves PA's Δ₁ presentation open.
-- This parameter is not discharged in the old track; Section 5 needs it.
variable [(𝗣𝗔 : Theory ℒₒᵣ).Δ₁]

/-- Local soundness for the bottom sentence suffices here. This theorem
does not assert that CT₀ already satisfies the displayed model premise. -/
theorem CT0_proves_consistency_of_bot_sound
    (hsound : ∀ (W : Type) [ORingStructure W] [W ⊧ₘ* 𝗣𝗔] (T : W → Prop),
      (expanded T).toStruc ⊧* CT0 →
      (𝗣𝗔 : Theory ℒₒᵣ).Provable (⌜(⊥ : Sentence ℒₒᵣ)⌝ : W) → T Reflection.bot) :
    CT0 ⊢ lift ((↑((𝗣𝗔 : Theory ℒₒᵣ).consistent) : Sentence ℒₒᵣ)) := by
  apply proveIn Cbase_sub_CT0
  intro W _ _ T cl hm
  apply Semiformula.models_lMap.mpr
  apply models_iff.mpr
  exact (consistent.defined (V := W) 𝗣𝗔).mpr fun hp =>
    not_truth_bot cl (hsound W T hm hp)

def ArithmeticallyConservative (S : Theory L) : Prop :=
  ∀ σ : Sentence ℒₒᵣ, (S ⊢ lift σ) → 𝗣𝗔 ⊢ σ

theorem not_conservative_of_proves_consistency {S : Theory L}
    (h : S ⊢ lift ((↑((𝗣𝗔 : Theory ℒₒᵣ).consistent) : Sentence ℒₒᵣ))) : ¬ArithmeticallyConservative S := by
  exact fun hc => consistent_unprovable 𝗣𝗔 (hc _ h)

theorem CTSnd_proves_consistency_of_CT0_proves_consistency
    (h : CT0 ⊢ lift ((↑((𝗣𝗔 : Theory ℒₒᵣ).consistent) : Sentence ℒₒᵣ))) :
    CTSnd ⊢ lift ((↑((𝗣𝗔 : Theory ℒₒᵣ).consistent) : Sentence ℒₒᵣ)) :=
  CTSnd_equiv_CT0.symm.le.pbl h

/-- Exact remaining application: given soundness of PA's internally coded
proofs of absurdity in CT₀, the paper's actual fixed-calculus CTSnd is
arithmetically nonconservative. -/
theorem CTSnd_not_conservative_of_CT0_bot_sound
    (hsound : ∀ (W : Type) [ORingStructure W] [W ⊧ₘ* 𝗣𝗔] (T : W → Prop),
      (expanded T).toStruc ⊧* CT0 →
      (𝗣𝗔 : Theory ℒₒᵣ).Provable (⌜(⊥ : Sentence ℒₒᵣ)⌝ : W) → T Reflection.bot) :
    ¬ ArithmeticallyConservative CTSnd :=
  not_conservative_of_proves_consistency
    (CTSnd_proves_consistency_of_CT0_proves_consistency
      (CT0_proves_consistency_of_bot_sound hsound))

end PropSnd.Hilbert.Object
