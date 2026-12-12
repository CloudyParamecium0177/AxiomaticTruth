import PropSnd.NumeralRule.FoundationFreeNames
import PropSnd.NumeralRule.FinitePremiseDeduction
import PropSnd.NumeralRule.FiniteConjunctionProofCode

/-! No separate shift premise for a genuine list of sentences: use the
structural Foundation free-name test, checked also on arbitrary
internal (nonstandard) formulas. -/
namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.NumeralRule.FoundationFreeNames
open scoped LO.FirstOrder.Arithmetic
noncomputable section
local instance paDeltaFiniteClosed : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def ClosedAxiomList (K : V) : Prop :=
  Seq K ∧ ∀ i < lh K, ClosedFormula (znth K i)

theorem ClosedAxiomList.complements_fixed {K : V} (h : ClosedAxiomList K) :
    ∀ i < lh K, shift ℒₒᵣ (neg ℒₒᵣ (znth K i)) = neg ℒₒᵣ (znth K i) :=
  fun i hi => (h.2 i hi).neg_shift

theorem finite_deduction_closed {K w : V} (hK : ClosedAxiomList K)
    (hw : ClosedFormula w) :
    Provable K w ↔ FromPremiseConjunction K w :=
  finite_deduction_iff hK.1 hw.1 (fun i hi => (hK.2 i hi).1) hK.complements_fixed

theorem finite_deduction_reverse_closed_code {K d w : V} (hK : ClosedAxiomList K)
    (hw : ClosedFormula w)
    (hd : (𝗣𝗔 : ArithmeticTheory).Proof d (neg ℒₒᵣ (fullConjunction K) ^⋎ w)) :
    Proof K (mpProofCode (fullConjunction K) w d (conjunctionProof K (lh K))) w :=
  finite_deduction_reverse_code hK.1 hw.1 (fun i hi => (hK.2 i hi).1) hd

end
end PropSnd.NumeralRule.FinitePAProof
