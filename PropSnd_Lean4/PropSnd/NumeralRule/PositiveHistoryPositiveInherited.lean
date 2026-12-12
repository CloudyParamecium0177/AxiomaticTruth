import PropSnd.NumeralRule.PositiveHistoryInitGuard
import PropSnd.NumeralRule.PositiveHistoryInitLow
import PropSnd.NumeralRule.NativeFixedFormulaQuote
import PropSnd.NumeralRule.PositiveHistoryRankMonotonicity

/-! The inherited disjunct of positive introspection. The fresh numeral-rule
branch needs its own ordinary graph and terminal transport. -/
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.Hilbert
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open LO.Entailment
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance positiveInheritedDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne

open private body closedCritical from PropSnd.NumeralRule.Interpretation in
open private encode_or from PropSnd.NumeralRule.NativeFixedFormulaQuote in
theorem vector_positive_inherited_terminal (i K w : V) :
    VBase K (imp (Internal.atCode vectorNamedProvability i K w)
      (Internal.atCode vectorNamedProvability (i+1) K w)) := by
  let b := vectorNamedProvability
  let p := Internal.atCode b i K w
  let q := exQ 1 (body b K w (variableTerm 1) (Internal.template b i K))
  have e : Internal.atCode b (i+1) K w = Code.or p q := by
    unfold Internal.atCode
    rw [Internal.template_succ,sub_or,closedCritical]
    rfl
  let P : Bootstrapping.Formula V ℒₒᵣ := ⟨encodeFormula p,(encode_signed p).1⟩
  let Q : Bootstrapping.Formula V ℒₒᵣ := ⟨encodeFormula q,(encode_signed q).1⟩
  have h : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ P ➝ P ⋎ Q := or₁!
  have hp := (tprovable_iff_provable (V:=V) (L:=ℒₒᵣ) (T:=𝗣𝗔)).mp h
  apply (vector_base_iff _ _).mpr
  change FinitePAProof.Provable _ (encodeFormula (imp p (Internal.atCode b (i+1) K w)))
  rw [e,encode_imp,encode_or,(encode_signed p).2.2]
  obtain ⟨d,hd⟩ := hp
  exact ⟨d,FinitePAProof.native_PA_proof_in_extension hd⟩

theorem truth_rank_positive_inherited {T : V → Prop} (cl : Clauses T) (θ : ThetaInduction T)
    (i K w : V)
    (old : T (Internal.atCode vectorNamedProvability i K
      (Internal.atCode vectorNamedProvability i K w))) :
    T (Internal.atCode vectorNamedProvability (i+1) K
      (Internal.atCode vectorNamedProvability (i+1) K w)) := by
  let b := vectorNamedProvability
  let p := Internal.atCode b i K w
  let q := Internal.atCode b (i+1) K w
  have hi : T (Internal.atCode b (i+1) K p) :=
    Internal.truth_atCode_mono cl θ b K p i (i+1) (lt_add_one i).le old
  exact truth_rank_succ_postcompose cl K i p q
    (Internal.sent_atCode b i K w) (Internal.sent_atCode b (i+1) K w)
    (vector_positive_inherited_terminal i K w) hi

end
end PropSnd.NumeralRule.PositiveHistory
