import TruthLib.EADenseCloseValue

/-! Numeral closure on internal EA syntax. This entry point has no truth or satisfaction predicates
and no fixed disquotation templates. The namespace of the existing projection
theorem is retained; the proof now precedes all its applications. -/

namespace TruthLib.EAPaperNumeralClosureComplete
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open EAPaperNumeralSatisfaction EAClosingDenseConstructors

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem exactNumeralLaws : NumeralCloseLaws V where
  sent := EADenseCloseValue.sent
  term := EADenseCloseValue.term
  value := EADenseCloseValue.value
  eq := denseClose_eq
  neg := denseClose_neg
  meet := denseClose_meet
  join := denseClose_join
  bind := denseClose_bind

end TruthLib.EAPaperNumeralClosureComplete
