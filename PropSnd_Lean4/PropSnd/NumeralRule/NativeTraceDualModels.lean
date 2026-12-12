import PropSnd.NumeralRule.NativeTraceDual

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


open NativeExpanded PropSnd.Rigidity

theorem untyped_slot {U : V → Prop} (h : (expanded U).toStruc ⊧* untypedCT0) :
    (expanded fun s => U (chosenRho.eval s)).toStruc ⊧* untypedCT0 :=
  untyped_preserves_test chosenTest h

theorem chosenUniversal_preserves (typed : Bool) {T : V → Prop}
    (h : (expanded T).toStruc ⊧* universalTheory typed) :
    (expanded fun s => T (chosenRho.eval s)).toStruc ⊧* universalTheory typed :=
  SingleTest.preserves_universal chosenTest typed h

/-- Both conventions allow the entire original arithmetic domain and
the literal input program. There is no re-typing of the output predicate. -/
theorem chosenDual_preserves (typed : Bool) {T : V → Prop}
    (h : (expanded T).toStruc ⊧* theory typed) :
    (expanded fun s => T (chosenDual.eval s)).toStruc ⊧* theory typed :=
  SingleTest.preserves chosenTest typed h

theorem chosenDual_compositional (typed : Bool) : theory typed ⊢ compPreimage chosenDual :=
  SingleTest.compositional chosenTest typed

theorem chosenDual_interprets (typed : Bool) (σ : Sentence L) (h : theory typed ⊢ σ) :
    theory typed ⊢ substT (preimageTruth chosenDual) σ :=
  SingleTest.interprets chosenTest typed σ h


end
end PropSnd.NumeralRule.NativeTrace
