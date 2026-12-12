import PropSnd.NumeralRule.PositiveHistoryStandardStart
import PropSnd.Reflection.FoundationTruthChart

namespace PropSnd.NumeralRule.Internal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Reflection
open PropSnd.NumeralRule.CountableWitness
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1800000

/-- Monotonicity on the original truth predicate, for arbitrary internal
indices of the literal rank compiler. This is not a PA proof-code generator. -/
theorem truth_atCode_mono {T : V → Prop} (cl : Clauses T) (θ : ThetaInduction T)
    (base : Semisentence ℒₒᵣ 2) (k w lo hi : V) (hle : lo ≤ hi) :
    T (atCode base lo k w) → T (atCode base hi k w) := by
  intro start
  let f : V → V := fun i => atCode base (lo+i) k w
  haveI : Language.DefinableFunction₁ ℒₒᵣ f := by
    unfold f atCode template
    arith_def
  have all := definable_truth_trace θ f (hi-lo+1) (by
    intro i _ ih
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · simpa only [f,add_zero] using start
    · have pred := ih j (lt_add_one j)
      change T (atCode base (lo+(j+1)) k w)
      rw [← add_assoc,truth_atCode_succ cl]
      exact Or.inl pred)
  have done := all (hi-lo) (lt_add_one _)
  change T (atCode base (lo+(hi-lo)) k w) at done
  simpa only [add_comm lo,tsub_add_cancel_of_le hle] using done

theorem standard_consistency_of_internal {T : V → Prop}
    (cl : Clauses T) (θ : ThetaInduction T)
    (base : Semisentence ℒₒᵣ 2) (k w r : V)
    (hr : Nonstandard r) (hΩ : ¬ T (atCode base r k w)) :
    ∀ n : ℕ, ¬Level (fun a b => Semiformula.Evalbm V ![a,b] base) n k w := by
  intro n hp
  exact hΩ (truth_atCode_mono cl θ base k w (n:V) r (hr n).le
    ((truth_atCode_standard cl base n k w).mpr hp))

end PropSnd.NumeralRule.Internal

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Arithmetic.Code PropSnd.Hilbert
open PropSnd.NumeralRule.CountableWitness PropSnd.NumeralRule.WitnessTable
open PropSnd.NumeralRule.WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- A single source-true internal consistency sentence at nonstandard
rank suffices for a deterministic choice from this very state. -/
theorem historyChoice_of_internalConsistency {T : V → Prop}
    (cl : Clauses T) (θ : ThetaInduction T)
    (s k b w p r : V) (hp : p ≤ s) (hr : Nonstandard r)
    (hk : ∀ i < len k, Sent (nth k i)) (hw : Sent w)
    (hΩ : T (Code.neg (Internal.atCode vectorNamedProvability r k w))) :
    ∃ j v, Semiformula.Eval (expanded T) ![k,b,w,p,j,v] Empty.elim
      (historyChoice vectorNamedProvability validFormula updateFormula) := by
  apply historyChoice_of_standardConsistency cl θ s k b w p r hp hr hk hw
  exact Internal.standard_consistency_of_internal cl θ vectorNamedProvability k w r hr
    ((cl.neg _ (Internal.sent_atCode vectorNamedProvability r k w)).mp hΩ)

end PropSnd.NumeralRule.PositiveHistory
