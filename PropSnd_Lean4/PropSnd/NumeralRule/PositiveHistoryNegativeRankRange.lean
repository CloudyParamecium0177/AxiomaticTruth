import PropSnd.NumeralRule.NativeNegativeQuery
import PropSnd.NumeralRule.PositiveHistoryInitGuard

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open PropSnd.NumeralRule.NativeNegativeQuery
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance negativeRangeDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne

private theorem literalQuery_sent {m f : V} (hf : Only 0 f) : Sent (literalQuery m f) := by
  unfold literalQuery
  apply sent_all
  intro x r hx
  rw [sub_imp,hf x r hx]
  have eq : replace x r (rangeBody m) = rangeBody m := by
    unfold rangeBody
    apply replace_qf_fixed
    intro j
    match j with
    | ⟨0,_⟩ | ⟨1,_⟩ => simp [sub_variableTerm,Ne.symm hx]
  rw [eq]

/-- One false numeral instance, after one negative lift, really refutes the
literal constructor's universal query in the same source rank. The
arithmetical implication used for postcomposition is an actual native PA
proof built from that witness, not a true sentence reclassified as provable. -/
theorem truth_rank_negative_range {T : V → Prop} (cl : Clauses T)
    (i K m x : V) :
    let u := replace 0 (num x) m
    let b := vectorNamedProvability
    T (Internal.atCode b (i+1) K (Code.neg (Internal.atCode b i K u))) →
    T (Internal.atCode b (i+1) K (Code.neg (literalQuery m (Internal.template b i K)))) := by
  let u := replace 0 (num x) m
  let b := vectorNamedProvability
  let f := Internal.template b i K
  let p := Code.neg (Internal.atCode b i K u)
  let q := Code.neg (literalQuery m f)
  have hp : Sent p := sentNeg _ (Internal.sent_atCode b i K u)
  have hq : Sent q := sentNeg _ (literalQuery_sent (Internal.only_template b K i))
  have hOrd : VBase K (imp p q) := by
    obtain ⟨d,hd⟩ := negative_query_native m f u x rfl
    exact (vector_base_iff K (imp p q)).mpr ⟨d,FinitePAProof.native_PA_proof_in_extension hd⟩
  exact truth_rank_succ_postcompose cl K i p q hp hq hOrd

end PropSnd.NumeralRule.PositiveHistory
