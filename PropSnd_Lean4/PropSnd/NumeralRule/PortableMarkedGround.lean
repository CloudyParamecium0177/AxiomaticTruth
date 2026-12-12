import PropSnd.NumeralRule.PortableGroundTruth
import PropSnd.NumeralRule.SlotChosenMarker

/-! Fixed single-witness interface. Neither the truth predicate nor
the chosen number is replaced by a new existential witness when this
interface is used. The ground language remains an explicit parameter. -/
namespace ATPortableBounded
open SlotDictionary.Frozen.Data

def MarkedGround {A : Type} [OfNat A 0] [OfNat A 1] [Add A] [Mul A] [LT A] [NatCast A]
    (L : GroundLanguage A) (T : A → Prop) (b : A) : Prop :=
  GroundTruth L T ∧ (∀ n : Nat, (n : A) < b) ∧
    chosenMarker.holds (fun _ => b) ∧ ∀ y < b, ¬chosenMarker.holds (fun _ => y)

end ATPortableBounded
