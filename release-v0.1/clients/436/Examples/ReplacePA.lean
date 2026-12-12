import TruthLib.Checker.ReplacePA

namespace TruthLib.PublicExamples
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Checker.Legacy
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- After a round trip the final formula and added hypotheses are the same;
the proof number need not be. -/
theorem round_trip_conclusion {k d p : V} (hd : Checker.Finite.Proof pa k d p) :
    Checker.Finite.Proof pa k (toLegacy (toModern d)) p :=
  toLegacy_finite (toModern_finite hd)

#print axioms Checker.Legacy.PA_toModern
#print axioms Checker.Legacy.PA_toLegacy

#print axioms round_trip_conclusion
end TruthLib.PublicExamples
