import PropSnd.NumeralRule.NativeGroundMarker
import PropSnd.NumeralRule.SlotChosenRho

/-! The fixed program of the selected Slot checker. In particular the
test used to locate the first hit is not replaced by a program with
merely the same existential closure. The ground source is explicit. -/
namespace PropSnd.NumeralRule.NativeRankSource
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object
open PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open PositiveHistory CountableWitness NamedEncode SlotDirectCutoff
open ATPortableBounded ATPortableBounded.SlotDictionary.Frozen.Data
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
attribute [local irreducible] chosen chosenTest dictionaryHit
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

theorem chosen_preserves {U : V → Prop} (ct : (expanded U).toStruc ⊧* CT0) :
    let T := fun s => U (chosenRho.eval s)
    (expanded T).toStruc ⊧* CT0 ∧ Simul.Reg T := raw_preserves ct chosenTest

theorem chosen_compositional : CT0 ⊢ compositionalPreimage chosenRho :=
  raw_compositional chosenTest

theorem chosen_noHit_iff (std : ∀ j : ℕ, ¬ dictionaryHit chosen j) :
    (CT0 ⊢ rigiditySentence chosenRho) ↔ CT0 ⊢ lift chosenNoHit := by
  rw [←same_theory,←same_theory (lift chosenNoHit),chosenNoHit_lift]
  exact rigidity_iff chosenTest (chosenTest_std_of_noHit std)

theorem chosen_not_proves {S : V → Prop} (g : GroundTruth (groundLanguage V) S)
    {p : V} (hit : dictionaryHit chosen p) : ¬ CT0 ⊢ lift chosenNoHit := by
  rw [←same_theory,chosenNoHit_lift]
  exact ground_not_proves g chosenTest ((chosenTest_exact p).mpr hit)

/-- The nonstandard least input in a single PA model forces the exact
standard-input equations in every PA model. -/
theorem chosen_standard {p : V} (large : Nonstandard p)
    (first : ∀ j < p, ¬dictionaryHit chosen j) :
    ∀ (W : Type) [ORingStructure W] [W ⊧ₘ* 𝗣𝗔], ∀ n : ℕ,
      chosenRho.eval (n : W) = (n : W) := by
  have std := standard_of_least chosenTest large
    (fun j hj h => first _ hj ((chosenTest_exact j).mp h))
  intro W _ _ n
  exact rhoBox_fixed_standard_of_nat_no_hit chosenTest std n

/-- All ranks, the actual PR program, and a countable countermodel.
The only source hypothesis about truth is the ground reading; bounded
induction, the mutable prefix, and the rank computations all refer to
the original named language after the pullback. -/
theorem chosen_result {S : V → Prop} (g : GroundTruth (groundLanguage V) S)
    {p : V} (large : Nonstandard p) (hit : dictionaryHit chosen p)
    (first : ∀ j < p, ¬dictionaryHit chosen j) :
    Primrec (Native.run chosenRho) ∧
    (∀ (W : Type) [ORingStructure W] [W ⊧ₘ* 𝗣𝗔], ∀ n : ℕ, chosenRho.eval (n : W) = (n : W)) ∧
    (𝗣𝗔 ⊢ Tags.idempotenceSentence chosenRho) ∧
    (𝗣𝗔 ⊢ preservesSentenceCodes chosenRho) ∧
    (CT0 ⊢ compositionalPreimage chosenRho) ∧
    (¬ CT0 ⊢ rigiditySentence chosenRho) ∧ Countermodel chosenTest := by
  obtain ⟨pr,_,idem,sent,comp,nrig,cm⟩ :=
    ground_result g chosenTest large ((chosenTest_exact p).mpr hit)
      (fun j hj h => first _ hj ((chosenTest_exact j).mp h))
  exact ⟨pr,chosen_standard large first,idem,sent,(same_theory _).mp comp,
    fun h => nrig ((same_theory _).mpr h),cm⟩

/-- When the given carrier is countable, the reversal is on this
carrier with this p, not a fresh countable elementary copy. -/
theorem chosen_reversal [Countable V] {S : V → Prop} (g : GroundTruth (groundLanguage V) S)
    {p : V} (large : Nonstandard p) (hit : dictionaryHit chosen p)
    (first : ∀ j < p, ¬dictionaryHit chosen j) :
    ∃ z, nativeTruthPullback S (signedPrefix p z) ∧
      ∃ U : V → Prop, (expanded U).toStruc ⊧* rigidityTheory ∧
        (expanded fun s => U (chosenRho.eval s)).toStruc ⊧* rigidityTheory ∧
        ∃ r, Reversal chosenTest U p z r :=
  ground_reversal g chosenTest large ((chosenTest_exact p).mpr hit)
    (fun j hj h => first _ hj ((chosenTest_exact j).mp h))

end
end PropSnd.NumeralRule.NativeRankSource
