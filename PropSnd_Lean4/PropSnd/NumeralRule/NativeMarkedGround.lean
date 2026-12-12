import PropSnd.NumeralRule.PortableMarkedGround
import PropSnd.NumeralRule.NativeGroundChosen
import PropSnd.NumeralRule.SlotChosenMarkerCheck

namespace PropSnd.NumeralRule.NativeRankSource
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open PositiveHistory CountableWitness NamedEncode SlotDirectCutoff
open ATPortableBounded ATPortableBounded.SlotDictionary.Frozen.Data
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
attribute [local irreducible] chosen chosenTest dictionaryHit chosenMarker
set_option maxRecDepth 4000
set_option maxHeartbeats 900000

theorem marked_iff (S : V → Prop) (p : V) :
    MarkedGround (groundLanguage V) S p ↔
    GroundTruth (groundLanguage V) S ∧ Nonstandard p ∧
      dictionaryHit chosen p ∧ ∀ j < p, ¬dictionaryHit chosen j := by
  have hm (x : V) : chosenMarker.holds (fun _ => x) ↔ dictionaryHit chosen x := by
    have e : (fun _ : Fin 1 => x) = ![x] := by funext i; fin_cases i; rfl
    rw [e,chosenMarker_iff]
  simp only [MarkedGround,Nonstandard,hm]

def SelectedConclusion : Prop :=
  Primrec (Native.run chosenRho) ∧
    (∀ (W : Type) [ORingStructure W] [W ⊧ₘ* 𝗣𝗔], ∀ n : ℕ, chosenRho.eval (n : W) = (n : W)) ∧
    (𝗣𝗔 ⊢ Tags.idempotenceSentence chosenRho) ∧
    (𝗣𝗔 ⊢ preservesSentenceCodes chosenRho) ∧
    (CT0 ⊢ compositionalPreimage chosenRho) ∧
    (¬ CT0 ⊢ rigiditySentence chosenRho) ∧ Countermodel chosenTest

theorem of_marked_ground {S : V → Prop} {p : V} (h : MarkedGround (groundLanguage V) S p) :
    SelectedConclusion := by
  obtain ⟨g,large,hit,first⟩ := (marked_iff _ _).mp h
  exact chosen_result g large hit first

theorem of_marked_same_domain [Countable V] {S : V → Prop} {p : V}
    (h : MarkedGround (groundLanguage V) S p) :
    ∃ z, nativeTruthPullback S (signedPrefix p z) ∧
      ∃ U : V → Prop, (expanded U).toStruc ⊧* rigidityTheory ∧
        (expanded fun s => U (chosenRho.eval s)).toStruc ⊧* rigidityTheory ∧
        ∃ r, Reversal chosenTest U p z r := by
  obtain ⟨g,large,hit,first⟩ := (marked_iff _ _).mp h
  exact chosen_reversal g large hit first

end
end PropSnd.NumeralRule.NativeRankSource
