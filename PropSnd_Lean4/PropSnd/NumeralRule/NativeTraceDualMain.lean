import PropSnd.NumeralRule.NativeTraceDualWitness

namespace PropSnd.NumeralRule.NativeTrace
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Witness Code PositiveHistory NativeExistential
open ATPortableBounded.GroundTrace NativeRankSource SlotDirectCutoff
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 6000
set_option maxHeartbeats 240000
attribute [local irreducible] chosenTest


/-- The full fixed-program assertion for the original marker and the
primitive-existential grammar. The source is the single closed arithmetic
proposition checked by the matching tower development. -/
theorem chosen_idempotent_counterexample (h : Source) :
    Primrec (Native.run chosenDual) ∧ Primrec (fun n : ℕ => chosenDual.eval n) ∧
    ProvablyFunctional chosenDual.graph.val ∧
    (∀ n : ℕ, Native.run chosenDual n = n) ∧
    (∀ (W : Type) [ORingStructure W] [W ⊧ₘ* 𝗣𝗔] (n : ℕ), chosenDual.eval (n:W) = (n:W)) ∧
    (∀ (W : Type) [ORingStructure W] [W ⊧ₘ* 𝗣𝗔] (s : W), ¬ Sent s → chosenDual.eval s = s) ∧
    (𝗣𝗔 ⊢ preservesSentenceCodes chosenDual) ∧
    (𝗣𝗔 ⊢ Tags.idempotenceSentence chosenDual) ∧
    (𝗣𝗔 ⊢ NativeExpanded.fixesOffSentence chosenDual) ∧
    (∀ typed : Bool, (theory typed ⊢ compPreimage chosenDual) ∧
      (¬ theory typed ⊢ rigiditySentence chosenDual) ∧
      (∀ σ : Sentence L, theory typed ⊢ σ → theory typed ⊢ substT (preimageTruth chosenDual) σ) ∧
      ∀ (W : Type) [ORingStructure W] [W ⊧ₘ* 𝗣𝗔] (U : W → Prop),
        (expanded U).toStruc ⊧* theory typed →
        (expanded fun s => U (chosenDual.eval s)).toStruc ⊧* theory typed) ∧
    (∃ (W : Type) (_ : ORingStructure W) (_ : W ⊧ₘ* 𝗣𝗔) (_ : Countable W) (U : W → Prop),
      let T := fun s => U (chosenDual.eval s)
      (∀ typed : Bool, (expanded U).toStruc ⊧* theory typed ∧
        (expanded T).toStruc ⊧* theory typed) ∧
      Simul.Reg U ∧ Simul.Reg T ∧
      ∃ e : W, Sent e ∧ (∀ n : ℕ, (n:W) < e) ∧ U e ∧ ¬ T e) :=
  PropSnd.Rigidity.SingleTest.of_switch chosenTest (chosenTest_standard h) (chosenDual_countable h)

end
end PropSnd.NumeralRule.NativeTrace
