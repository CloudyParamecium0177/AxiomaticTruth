import PropSnd.NumeralRule.WitnessTupleFold
import PropSnd.NumeralRule.BaseDeductionSentence
import PropSnd.NumeralRule.WitnessTupleTerminal
import PropSnd.NumeralRule.FinitePAProofEmpty

namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert
open scoped LO.FirstOrder.Arithmetic
noncomputable section
local instance : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1000000

def prependTotalSentence : Sentence ℒₒᵣ :=
  “∀ a u, ∃ t, !adjoinDef t a u”

def prependLengthSentence : Sentence ℒₒᵣ :=
  “∀ t a u, !adjoinDef t a u → ∀ j, !lenDef j u → !lenDef (j+1) t”

def prependHeadSentence : Sentence ℒₒᵣ :=
  “∀ t a u, !adjoinDef t a u → !nthDef a t 0”

def prependTailSentence : Sentence ℒₒᵣ :=
  “∀ t a u, !adjoinDef t a u → ∀ i b, !nthDef b u i → !nthDef b t (i+1)”

private theorem tuple_arith_PA : 𝗘𝗤 ⪯ 𝗣𝗔 :=
  Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁))
    (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))

theorem prependTotal_PA : 𝗣𝗔 ⊢ prependTotalSentence := by
  haveI := tuple_arith_PA
  apply provable_of_models.{0}
  intro M _ _
  simp [prependTotalSentence,models_iff,adjoin_defined.iff]

theorem prependLength_PA : 𝗣𝗔 ⊢ prependLengthSentence := by
  haveI := tuple_arith_PA
  apply provable_of_models.{0}
  intro M _ _
  simp [prependLengthSentence,models_iff,adjoin_defined.iff,len_defined.iff]
  intro _ _ _ rfl
  simp

theorem prependHead_PA : 𝗣𝗔 ⊢ prependHeadSentence := by
  haveI := tuple_arith_PA
  apply provable_of_models.{0}
  intro M _ _
  simp [prependHeadSentence,models_iff,adjoin_defined.iff,nth_defined.iff]
  intro _ _ _ rfl
  simp

theorem prependTail_PA : 𝗣𝗔 ⊢ prependTailSentence := by
  haveI := tuple_arith_PA
  apply provable_of_models.{0}
  intro M _ _
  simp [prependTailSentence,models_iff,adjoin_defined.iff,nth_defined.iff]
  intro _ _ _ rfl
  simp

theorem tuple_arithmetic_proof {σ : Sentence ℒₒᵣ} (h : 𝗣𝗔 ⊢ σ) :
    (𝗣𝗔 : ArithmeticTheory).Provable (⌜σ⌝ : V) := by
  let b : 𝗣𝗔 ⊢! σ := Classical.choice h
  exact ⟨_,proof_of_quote_proof (V:=V) b⟩

open PropSnd.Arithmetic.Code PropSnd.NumeralRule.NamedEncode
open PropSnd.NumeralRule.NativeAbstraction PropSnd.NumeralRule.WitnessVectorBase
open PropSnd.Definability (successorNumeral)
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

open private SeqProof seqEx seqWk from PropSnd.NumeralRule.NativeQuantifierTranspose

theorem vector_exists_num {k x p a : V} :
    VBase k (replace x (num a) p) → VBase k (exQ x p) := by
  rw [vector_base_iff,vector_base_iff]
  let q := encodeFormula p
  let m := abstractFree 0 x q
  have hq : IsFormula ℒₒᵣ q := (encode_signed p).1
  have hm : IsSemiformula ℒₒᵣ 1 m := by simpa [m] using abstractFree_arity x hq
  have hNeg (q : V) : encodeFormula (Code.neg q) = neg ℒₒᵣ (encodeFormula q) := by
    rw [←(encode_signed q).2.2]
    simp [encodeFormula,encodeComplement,formulaPair_neg]
  have he : encodeFormula (exQ x p) = ^∃ m := by
    unfold exQ
    rw [hNeg,encode_oldAll,hNeg,abstractFree_neg x hq,neg_all hm.isUFormula.neg,
      hm.isUFormula.neg_neg]
  have hI : substs1 ℒₒᵣ (successorNumeral a) m = encodeFormula (replace x (num a) p) :=
    instantiate_encodeFormula x a p
  rw [he,←hI]
  intro h
  obtain ⟨d,hd⟩ := h
  let K := encodePremises (vectorToSeq k)
  let z := substs1 ℒₒᵣ (successorNumeral a) m
  let B : V := ^∃ m
  let S : V := {B}
  have ht : IsTerm ℒₒᵣ (successorNumeral a) := by
    rw [←encode_numeral]
    exact encodeTerm_arity (0:V) (num a)
  have hz : IsFormula ℒₒᵣ z := by simpa [z, hI] using (encode_signed (replace x (num a) p)).1
  have hB : IsFormula ℒₒᵣ B := by simp [B,hm]
  have hS : IsFormulaSet ℒₒᵣ S := by simp [S,hB]
  have hSub : ({z}:V) ⊆ insert z S := by
    intro i hi
    have he : i=z := by simpa using hi
    exact he.symm ▸ (by simp : z∈insert z S)
  have hLift := seqWk (K:=K) (S:=insert z S) (by simp [hz,hS]) hSub hd
  exact ⟨_,seqEx hS (show (^∃ m) ∈ S by simp [S,B]) ht hLift⟩

end
end PropSnd.NumeralRule.WitnessTable
