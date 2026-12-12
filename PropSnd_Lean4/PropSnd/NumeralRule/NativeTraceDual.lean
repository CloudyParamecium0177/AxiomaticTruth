import PropSnd.NumeralRule.NativeTraceSource
import PropSnd.Rigidity.SingleTest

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


open PropSnd.Rigidity

def chosenDual : Program := conjugate chosenRho

theorem chosenDual_eval (s : V) : chosenDual.eval s = dual (chosenRho.eval (dual s)) := rfl

theorem chosenDual_std (h : Source) (n : ℕ) : chosenDual.eval (n : V) = (n : V) :=
  conjugate_standard chosenRho ((of_source h).2.1 V) n

theorem chosenDual_run (h : Source) (n : ℕ) : Native.run chosenDual n = n :=
  run_of_standard chosenDual (fun _ _ _ => chosenDual_std h) n

theorem chosenDual_off (s : V) (h : ¬Sent s) : chosenDual.eval s = s :=
  SingleTest.fixed_off chosenTest s h

theorem chosenDual_sent (s : V) (h : Sent s) : Sent (chosenDual.eval s) :=
  SingleTest.sent chosenTest s h

theorem chosenDual_idem (s : V) : chosenDual.eval (chosenDual.eval s) = chosenDual.eval s :=
  SingleTest.idempotent chosenTest s

theorem pa_chosenDual_sent : 𝗣𝗔 ⊢ preservesSentenceCodes chosenDual :=
  SingleTest.pa_sent chosenTest

theorem pa_chosenDual_off : 𝗣𝗔 ⊢ NativeExpanded.fixesOffSentence chosenDual :=
  SingleTest.pa_off chosenTest

theorem pa_chosenDual_idem : 𝗣𝗔 ⊢ Tags.idempotenceSentence chosenDual :=
  SingleTest.pa_idem chosenTest


end
end PropSnd.NumeralRule.NativeTrace
