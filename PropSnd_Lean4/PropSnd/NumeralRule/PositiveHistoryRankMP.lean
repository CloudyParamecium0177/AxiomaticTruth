import PropSnd.NumeralRule.PositiveHistoryRankAnd
import PropSnd.NumeralRule.PositiveHistoryInitLow
import PropSnd.NumeralRule.PositiveHistoryInitGuard

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert
open PropSnd.NumeralRule.WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
open private vector_conj_projection from PropSnd.NumeralRule.PositiveHistoryInitLow

/-- Closure of the literal successor-rank queries under modus ponens in
the original U. Rank conjunction is proved via predicative local induction. -/
theorem truth_rank_succ_mp {T : V → Prop} (cl : Clauses T) (θ : ThetaInduction T)
    (n k p q : V) (hp : Sent p) (hq : Sent q) :
    T (Internal.atCode vectorNamedProvability (n+1) k p) →
    T (Internal.atCode vectorNamedProvability (n+1) k (Code.imp p q)) →
    T (Internal.atCode vectorNamedProvability (n+1) k q) := by
  intro hP hI
  let a := Code.imp p q
  let A := Code.and p a
  have ha : Sent a := sentImp _ _ hp hq
  have hA : Sent A := sentAnd _ _ hp ha
  have hJ := truth_rank_and cl θ (n+1) k p a hp ha hP hI
  apply truth_rank_succ_postcompose cl k n A q hA hq ?_ hJ
  apply (vector_base_deduction hA).mp
  have H : VBase (concat k A) A := vector_base_axiom k A
  exact vector_base_mp
    (vector_base_mp (vector_conj_projection (concat k A) p a false) H)
    (vector_base_mp (vector_conj_projection (concat k A) p a true) H)

end PropSnd.NumeralRule.PositiveHistory
