import PropSnd.NumeralRule.PositiveHistoryD2OpenStep
import PropSnd.NumeralRule.PositiveHistoryD2Induction
import PropSnd.NumeralRule.PositiveHistoryNativeLob

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Actual native PA proof existence for the original named vector-rank
D2 implication, uniformly over arbitrary internally coded ranks. -/
theorem literalVectorD2_all (i K : V) : LiteralVectorD2 i K := by
  intro p q hp hq
  exact native_encodedD2_all_of_rankAnd_step i K p q hp hq (fun j => native_open_rankAnd_step j K)

end PropSnd.NumeralRule.PositiveHistory
