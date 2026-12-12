import PropSnd.NumeralRule.PositiveHistoryObject
import PropSnd.NumeralRule.PositiveHistoryNativeLobSource

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Witness
open PropSnd.NumeralRule.CountableWitness
open scoped LO.FirstOrder.Arithmetic

/-- This assembles preservation from an actual all-rank checker D2 law.
The arithmetic cutoff can still be any program for this preservation
direction; the countable disagreement direction requires a realized hit. -/
theorem rhoBox_proves_compositional_of_literal_d2 (test : Program)
    (d2 : ∀ (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (i K : V), LiteralVectorD2 i K) :
    rigidityTheory ⊢ compositionalPreimage (rhoActual test descentMajorant) := by
  apply rhoBox_proves_compositional_of_source_lob
  intro V _ _ T ct _ p z a _ _ _ _ _ _ _
  exact initialLob_of_literal_d2 ct p z a (d2 V (a+1) (vectorPrefixTheory p z))

/-- No separate odd (standard) or even (possibly nonstandard) Löb
hypotheses remain once the actual checker D2 law is provided on the model. -/
theorem rhoBox_not_proves_rigidity_of_literal_d2
    {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] [Countable V]
    {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0) (test : Program)
    (p z : V) (hp : Nonstandard p) (hit : test.eval p = 1) (first : ∀ j < p, test.eval j ≠ 1)
    (chosen : CanonicalSignTable p z ∧ T (signedPrefix p z))
    (d2 : ∀ i K : V, LiteralVectorD2 i K) :
    ¬ rigidityTheory ⊢ rigiditySentence (rhoActual test descentMajorant) := by
  apply rhoBox_not_proves_rigidity_of_lob ct test p z hp hit first chosen
  · intro a
    exact initialLob_of_literal_d2 ct p z (a : V) (d2 ((a : V)+1) (vectorPrefixTheory p z))
  · intro U ctU _ _ _ a _ _
    exact initialLob_of_literal_d2 ctU p z a (d2 (a+1) (vectorPrefixTheory p z))

#print axioms rhoBox_proves_compositional_of_literal_d2
#print axioms rhoBox_not_proves_rigidity_of_literal_d2

end PropSnd.NumeralRule.PositiveHistory
