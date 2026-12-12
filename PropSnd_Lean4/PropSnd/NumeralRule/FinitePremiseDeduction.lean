import PropSnd.NumeralRule.FinitePremiseCollapse
import PropSnd.NumeralRule.FinitePremiseReverse

namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Exact internal deduction for the chosen native PA+K and ordinary PA
proof checkers, with no standard-length restriction. The shift equations
are the necessary closed-context interface to the native eigenvariable rules. -/
theorem finite_deduction_iff {K w : V} (hs : Seq K) (hw : IsFormula ℒₒᵣ w)
    (hK : ∀ j < lh K, IsFormula ℒₒᵣ (znth K j))
    (hfix : ∀ j < lh K, shift ℒₒᵣ (neg ℒₒᵣ (znth K j)) = neg ℒₒᵣ (znth K j)) :
    Provable K w ↔ FromPremiseConjunction K w :=
  ⟨finite_deduction_forward hw hK hfix,finite_deduction_reverse hs hw hK⟩

end PropSnd.NumeralRule.FinitePAProof
