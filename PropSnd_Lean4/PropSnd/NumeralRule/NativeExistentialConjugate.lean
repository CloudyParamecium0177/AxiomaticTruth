import PropSnd.Rigidity.SingleTest
import PropSnd.NumeralRule.NativeExpandedAll

/-! The syntax program for the primitive-existential presentation is
F ∘ ρ ∘ F, where F is its own (provable, literal) inverse. -/
namespace PropSnd.NumeralRule.NativeExistential
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Witness Code PositiveHistory
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 200000

open PropSnd.Rigidity
def rho : Program := conjugate NativeExpanded.rho

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem rho_eval (s : V) : rho.eval s = dual (NativeExpanded.rho.eval (dual s)) := rfl

theorem rho_primrec : Primrec (Native.run rho) := Native.run_primrec _

theorem rho_total : ProvablyFunctional rho.graph.val := provablyFunctional_program _

theorem rho_standard (n : ℕ) : rho.eval (n : V) = (n : V) :=
  SingleTest.fixed_standard NativeExpanded.marker NativeExpanded.marker_std n

theorem run_standard (n : ℕ) : Native.run rho n = n :=
  NativeTrace.run_of_standard rho (fun _ _ _ => rho_standard) n

theorem rho_off (s : V) (h : ¬Sent s) : rho.eval s = s :=
  SingleTest.fixed_off NativeExpanded.marker s h

theorem rho_sent (s : V) (h : Sent s) : Sent (rho.eval s) :=
  SingleTest.sent NativeExpanded.marker s h

theorem rho_idempotent (s : V) : rho.eval (rho.eval s) = rho.eval s :=
  SingleTest.idempotent NativeExpanded.marker s

theorem pa_rho_sent : 𝗣𝗔 ⊢ preservesSentenceCodes rho :=
  SingleTest.pa_sent NativeExpanded.marker

theorem pa_rho_off : 𝗣𝗔 ⊢ NativeExpanded.fixesOffSentence rho :=
  SingleTest.pa_off NativeExpanded.marker

theorem pa_rho_idempotent : 𝗣𝗔 ⊢ Tags.idempotenceSentence rho :=
  SingleTest.pa_idem NativeExpanded.marker

theorem preserves (typed : Bool) {T : V → Prop}
    (h : (expanded T).toStruc ⊧* theory typed) :
    (expanded fun s => T (rho.eval s)).toStruc ⊧* theory typed :=
  SingleTest.preserves NativeExpanded.marker typed h

theorem proves_compositional (typed : Bool) : theory typed ⊢ compPreimage rho :=
  SingleTest.compositional NativeExpanded.marker typed

theorem interprets (typed : Bool) (σ : Sentence L) (h : theory typed ⊢ σ) :
    theory typed ⊢ substT (preimageTruth rho) σ :=
  SingleTest.interprets NativeExpanded.marker typed σ h


end
end PropSnd.NumeralRule.NativeExistential
