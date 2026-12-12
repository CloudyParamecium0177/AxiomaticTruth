import PropSnd.NumeralRule.PositiveHistoryVectorParity
import PropSnd.NumeralRule.WitnessVectorSound
import PropSnd.NumeralRule.FinitePAReflection

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.NumeralRule.CountableWitness PropSnd.NumeralRule.WitnessVectorBase
open PropSnd.Reflection.OldKernel
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

open private vectorPrefix_nth from PropSnd.NumeralRule.PositiveHistoryVectorParity

/-- With a source CT₀ and its accepted prefix, exact reflection over the
literal vector prefix is derived, not supplied as a separate hypothesis. -/
theorem vectorSigmaOne_first_nonstandard_CT0 {T : V → Prop}
    (ct : (expanded T).toStruc ⊧* CT0)
    (p z : V) (hpref : T (signedPrefix p z))
    (hσ : T (vectorSigma p z 1)) :
    ∃ h ≤ p, h%2=1 ∧ Nonstandard h ∧
      T (Parity.q vectorNamedProvability (vectorPrefixTheory p z) h) ∧
      ∀ i<h, ¬T (Parity.q vectorNamedProvability (vectorPrefixTheory p z) i) := by
  have cl := extractClauses T (ct.models_set (Cbase_sub_CT0 (Or.inr rfl)))
  have hθ : (expanded T).toStruc ⊧ inductionSentenceRaw thetaB :=
    ct.models_set (Or.inr ⟨⟨4,thetaB⟩,rfl⟩)
  have ind := thetaInduction_of_modelsRaw hθ
  refine vectorSigmaOne_first_nonstandard cl ind p z (fun _ hw h => ?_) hσ
  refine vector_named_finite_reflection ct (fun i hi => ?_) hw h
  rw [vectorPrefix_nth p z i hi]
  exact ⟨signedPrefix_sent z p,hpref⟩

#print axioms vectorSigmaOne_first_nonstandard_CT0

end PropSnd.NumeralRule.PositiveHistory
