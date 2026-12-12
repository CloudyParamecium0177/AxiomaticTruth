import PropSnd.NumeralRule.PositiveHistorySourceCoding
import PropSnd.Definability.BoundedPredicate

/-! Canonical binary coding of the sentence-restricted source prefix.
The stored bits use exactly the literal sign-bit reader of the history
tables, including at nonstandard positions. -/
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert.Object
open PropSnd.Definability WitnessTable
open scoped LO.FirstOrder.Arithmetic
open private powTwo two from PropSnd.NumeralRule.WitnessTable

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private noncomputable def power (n : V) : V := (powTwo .arg).eval n

local instance : Language.DefinableFunction₁ ℒₒᵣ (power (V := V)) := by
  unfold power
  infer_instance

private theorem power_exp : ∀ n : V, power n = Exp.exp n := by
  apply paInd
  · arith_def
  · simp [power,powTwo,Program.loop]
  · intro n ih
    rw [exp_succ,← ih]
    unfold power powTwo Program.loop
    rw [Program.eval_call]
    simp only [Program.eval_pair, Program.eval_arg, Program.eval_zero]
    rw [Program.eval_rec_succ]
    simp [two,Program.acc]

theorem history_bit_iff_mem (z i : V) :
    (signBit (.fst .arg) (.snd .arg)).eval ⟪z,i⟫ = 1 ↔ i ∈ z := by
  simp only [signBit,powTwo,Program.loop,Program.eval_modulo,Program.eval_quot,
    Program.eval_call,Program.eval_pair,Program.eval_snd,Program.eval_fst,Program.eval_arg,pi₁_pair,pi₂_pair,Program.eval_zero]
  change ((z / power i) % (two.eval ⟪z,i⟫) = 1) ↔ _
  rw [power_exp]
  simpa [two] using (LenBit.iff_rem (a:=z) (i:=Exp.exp i)).symm

theorem history_bit_eq_zero_iff_not_mem (z i : V) :
    (signBit (.fst .arg) (.snd .arg)).eval ⟪z,i⟫ = 0 ↔ i ∉ z := by
  simp only [signBit,powTwo,Program.loop,Program.eval_modulo,Program.eval_quot,
    Program.eval_call,Program.eval_pair,Program.eval_snd,Program.eval_fst,Program.eval_arg,pi₁_pair,pi₂_pair,Program.eval_zero]
  change ((z / power i) % (two.eval ⟪z,i⟫) = 0) ↔ _
  rw [power_exp]
  simpa [two] using (not_lenbit_iff_rem (a:=z) (i:=Exp.exp i)).symm

/-- Unique, canonically bounded sign-prefix z. Nonsentence/source-off
queries are not needed to read this particular table; its nonsentence
bits are zero by the sentence restriction, independently of U there. -/
theorem canonical_source_prefix_of_ind {U : V → Prop}
    (ind : (expanded U).toStruc ⊧ inductionSentenceRaw sourceCodingB) (p : V) :
    ∃! z : V, z < power p ∧ ∀ i < p,
      (signBit (.fst .arg) (.snd .arg)).eval ⟪z,i⟫ = 1 ↔ Code.Sent i ∧ U i := by
  obtain ⟨v,hv⟩ := raw_bounded_truth_table ind p
  let P : V → Prop := fun i => Program.sentenceTest.eval i = 1 ∧ nth v i = 1
  haveI : Language.DefinablePred ℒₒᵣ P := by
    unfold P
    apply Language.Definable.and <;> arith_def
  have eq (i : V) (hi : i < p) : P i ↔ Code.Sent i ∧ U i := by
    exact and_congr (Program.sentencePass i) (hv i hi.le).symm
  have h (z : V) :
      (z < Exp.exp p ∧ ∀ i < p, i ∈ z ↔ P i) ↔
      (z < power p ∧ ∀ i < p,
        (signBit (.fst .arg) (.snd .arg)).eval ⟪z,i⟫ = 1 ↔ Code.Sent i ∧ U i) := by
    rw [power_exp]
    apply and_congr_right
    intro _
    constructor <;> intro h i hi
    · exact (history_bit_iff_mem z i).trans ((h i hi).trans (eq i hi))
    · exact (history_bit_iff_mem z i).symm.trans ((h i hi).trans (eq i hi).symm)
  obtain ⟨z,hz,unique⟩ := arithmeticWord P p
  exact ⟨z,(h z).mp hz,fun y hy => unique y ((h y).mpr hy)⟩

theorem canonical_source_prefix_exact {U : V → Prop}
    (ind : (expanded U).toStruc ⊧ inductionSentenceRaw sourceCodingB) (p : V) :
    ∃! z : V, z < Exp.exp p ∧ ∀ i < p,
      (signBit (.fst .arg) (.snd .arg)).eval ⟪z,i⟫ = 1 ↔ Code.Sent i ∧ U i := by
  simpa only [power_exp] using canonical_source_prefix_of_ind ind p

theorem canonical_source_prefix_CT0_exact {U : V → Prop}
    (ct : (expanded U).toStruc ⊧* CT0) (p : V) :
    ∃! z : V, z < Exp.exp p ∧ ∀ i < p,
      (signBit (.fst .arg) (.snd .arg)).eval ⟪z,i⟫ = 1 ↔ Code.Sent i ∧ U i :=
  canonical_source_prefix_exact (ct.models_set (Or.inr ⟨⟨3,sourceCodingB⟩,rfl⟩)) p

end PropSnd.NumeralRule.PositiveHistory
