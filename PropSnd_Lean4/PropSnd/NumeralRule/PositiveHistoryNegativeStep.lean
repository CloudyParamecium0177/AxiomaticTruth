import PropSnd.NumeralRule.PositiveHistoryNegativeStepInduction
import PropSnd.NumeralRule.PositiveHistoryVectorTerminalSeed
import PropSnd.NumeralRule.Parity

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert
open PropSnd.NumeralRule.WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- The source-truth version of the literal step at an arbitrary internal
rank. This is not a primitive-recursive family of PA proofs. -/
theorem truth_rank_negative_step {T : V → Prop} (cl : Clauses T) (θ : ThetaInduction T)
    (r K w : V) (hw : Sent w) :
    T (Code.neg (Internal.atCode vectorNamedProvability r K w)) →
    T (Internal.atCode vectorNamedProvability (r+1) K
      (Code.neg (Internal.atCode vectorNamedProvability r K w))) := by
  intro H
  exact truth_rank_negative_step_of_terminal cl θ r K w hw
    (fun u m _ => vector_terminal_negative_lift cl K u m)
    ((cl.neg _ (Internal.sent_atCode _ _ _ _)).mp H)

/-- Exactly the step used by vector initialization at rank a+1. -/
theorem parity_literal_step {T : V → Prop} (cl : Clauses T) (θ : ThetaInduction T)
    (D a : V) :
    T (Code.neg (Parity.q vectorNamedProvability D a)) →
    T (Internal.atCode vectorNamedProvability (a+1) D
      (Code.neg (Parity.q vectorNamedProvability D a))) := by
  rw [Parity.q_exact,FreeGenerator.atCode_eq]
  exact truth_rank_negative_step cl θ a D (Code.neg (Code.eqn 0 0)) (sentNeg _ sentZeroEq)

end PropSnd.NumeralRule.PositiveHistory
