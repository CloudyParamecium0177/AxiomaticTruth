import PropSnd.NumeralRule.PortableGroundTrace
import PropSnd.NumeralRule.SlotChosenMarker

/-! This single-witness source proposition uses only raw arithmetic
operations and the literal common trees. No language, evaluation or
proof-checker parameter is selected by the model. -/
namespace ATPortableBounded.GroundTrace
open ATPortableBounded.SlotDictionary.Frozen.Data

def Marked {A : Type} [OfNat A 0] [OfNat A 1] [Add A] [Mul A] [LT A] [NatCast A]
    (S : A → Prop) (b : A) : Prop :=
  Reading S ∧ (∀ n : Nat, (n : A) < b) ∧
    chosenMarker.holds (fun _ => b) ∧ ∀ y < b, ¬chosenMarker.holds (fun _ => y)

end ATPortableBounded.GroundTrace
