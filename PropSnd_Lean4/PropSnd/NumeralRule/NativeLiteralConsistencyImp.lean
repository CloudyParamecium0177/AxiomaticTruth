import PropSnd.NumeralRule.NativeRankConsequence
import PropSnd.NumeralRule.WitnessVectorDeduction

/-! The syntax used for literal consistency is a negation; the syntax used for
the Löb premise is an implication to the fixed old contradiction. This module
transports actual ordinary PA proofs between them, without identifying codes. -/
namespace PropSnd.NumeralRule.NativeLiteralConsistencyImp
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness NamedEncode
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

open private encode_imp_native from PropSnd.NumeralRule.NativeRankConsequence
open PropSnd.Hilbert.Reflection (bot)

private def F (q : V) : Bootstrapping.Formula V ℒₒᵣ :=
  ⟨encodeFormula q, (encode_signed q).1⟩

private theorem F_neg (q : V) : F (neg q) = ∼F q := by
  apply Bootstrapping.Semiformula.ext
  change encodeFormula (Code.neg q) = Bootstrapping.neg ℒₒᵣ (encodeFormula q)
  rw [← (encode_signed q).2.2]
  simp [encodeFormula, encodeComplement, formulaPair_neg]

private theorem F_and (p q : V) : F (Code.and p q) = F p ⋏ F q := by
  apply Bootstrapping.Semiformula.ext
  simp [F, encodeFormula, formulaPair_and]

private theorem F_imp (p q : V) : F (imp p q) = F p ➝ F q := by
  apply Bootstrapping.Semiformula.ext
  change encodeFormula (imp p q) = (F p ➝ F q).val
  rw [encode_imp_native, Bootstrapping.Semiformula.imp_def (F p) (F q)]
  rfl

theorem proof_neg_to_imp_bot (q : V) : (𝗣𝗔 : ArithmeticTheory).Provable
    (encodeFormula (imp (neg q) (imp q bot))) := by
  apply (tprovable_iff_provable (L:=ℒₒᵣ) (V:=V) (T:=𝗣𝗔)
    (σ := F (imp (neg q) (imp q bot)))).mp
  rw [F_imp, F_neg, F_imp]
  classical
  cl_prover

theorem proof_imp_bot_to_neg (q : V) : (𝗣𝗔 : ArithmeticTheory).Provable
    (encodeFormula (imp (imp q bot) (neg q))) := by
  apply (tprovable_iff_provable (L:=ℒₒᵣ) (V:=V) (T:=𝗣𝗔)
    (σ := F (imp (imp q bot) (neg q)))).mp
  rw [F_imp, F_imp, F_neg]
  unfold bot
  rw [F_and, F_neg]
  classical
  cl_prover

open PropSnd.NumeralRule.WitnessVectorBase

theorem proof_explosion (q out : V) : (𝗣𝗔 : ArithmeticTheory).Provable
    (encodeFormula (imp q (imp (neg q) out))) := by
  apply (tprovable_iff_provable (L:=ℒₒᵣ) (V:=V) (T:=𝗣𝗔)
    (σ := F (imp q (imp (neg q) out)))).mp
  rw [F_imp,F_imp,F_neg]
  classical
  cl_prover

theorem vector_of_native_PA {K p : V}
    (h : (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula p)) : VBase K p := by
  obtain ⟨d,hd⟩ := h
  exact (vector_base_iff K p).mpr ⟨d,FinitePAProof.native_PA_proof_in_extension hd⟩

theorem vector_neg_to_imp_bot (K q : V) : VBase K (imp (neg q) (imp q bot)) :=
  vector_of_native_PA (proof_neg_to_imp_bot q)

theorem vector_imp_bot_to_neg (K q : V) : VBase K (imp (imp q bot) (neg q)) :=
  vector_of_native_PA (proof_imp_bot_to_neg q)

end
end PropSnd.NumeralRule.NativeLiteralConsistencyImp
