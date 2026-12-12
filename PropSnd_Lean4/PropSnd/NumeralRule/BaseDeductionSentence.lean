import PropSnd.NumeralRule.NativeClosedByInstantiation
import PropSnd.NumeralRule.NamedPremiseEncode
import PropSnd.NumeralRule.SingleDeductionExactPR
import Foundation.FirstOrder.Bootstrapping.Syntax.Proof.Coding
import PropSnd.Arithmetic.Verifier

/-! The exact standard syntax of the base deduction sentence, prior to
any recursive construction of higher-index proof codes. -/
namespace PropSnd.NumeralRule.NamedEncode
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic
noncomputable section
local instance paDelta : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne

private def namedImpGraph : Semisentence ℒₒᵣ 3 :=
  binaryApp (Program.imp (.fst .arg) (.snd .arg))

def baseDeductionSentence : Sentence ℒₒᵣ :=
  “∀ K v w, !seqDef K →
    (∀ j i p, !lhDef j K → i < j → !znthDef p K i → !sentenceDef p) →
    !sentenceDef v → !sentenceDef w →
    ((∃ J, !seqConsDef J K v ∧ !namedProvability J w) ↔
     (∃ c, !namedImpGraph c v w ∧ !namedProvability K c))”

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem encodePremises_append {K v : V} (hk : Seq K) :
    encodePremises (K ⁀' v) = encodePremises K ⁀' encodeFormula v := by
  rw [encodePremises,Seq.lh_seqCons _ hk,premisePrefix_succ]
  have hp : premisePrefix (K ⁀' v) (lh K) = premisePrefix K (lh K) := by
    refine Seq.lh_ext (premisePrefix_exact _ _).1 (premisePrefix_exact _ _).1 ?_ ?_
    · rw [(premisePrefix_exact _ _).2.1,(premisePrefix_exact _ _).2.1]
    · intro i x y hx hy
      have h₁ := (premisePrefix_exact (K ⁀' v) (lh K)).1
      have h₂ := (premisePrefix_exact K (lh K)).1
      have hi : i < lh K := by
        simpa only [(premisePrefix_exact (K ⁀' v) (lh K)).2.1] using h₁.lt_lh_of_mem hx
      rw [←h₁.znth_eq_of_mem hx,←h₂.znth_eq_of_mem hy,
        (premisePrefix_exact (K ⁀' v) (lh K)).2.2 _ hi,(premisePrefix_exact K (lh K)).2.2 _ hi]
      congr 1
      exact (hk.seqCons v).znth_eq_of_mem (Seq.subset_seqCons K v (hk.znth hi))
  rw [hp]
  have ev := (hk.seqCons v).znth_eq_of_mem (Seq.mem_seqCons K v)
  rw [ev]
  rfl

theorem namedBaseDeduction_model (K v w : V) (hk : Seq K)
    (hfix : shift ℒₒᵣ (encodeFormula v) = encodeFormula v) :
    FinitePAProof.Provable (encodePremises (K ⁀' v)) (encodeFormula w) ↔
      FinitePAProof.Provable (encodePremises K) (encodeFormula (Code.imp v w)) := by
  have hv := (encode_signed v).1
  have hw := (encode_signed w).1
  have hs : shift ℒₒᵣ (neg ℒₒᵣ (encodeFormula v)) = neg ℒₒᵣ (encodeFormula v) :=
    by rw [shift_neg hv,hfix]
  rw [encodePremises_append hk,encode_imp,(encode_signed v).2.2]
  constructor
  · rintro ⟨d,hd⟩
    exact ⟨_,FinitePAProof.exactDeductionCode_ok (encodePremises_exact K).1 hv hs hw hd⟩
  · rintro ⟨d,hd⟩
    exact ⟨_,FinitePAProof.reverseDeductionCode_ok (encodePremises_exact K).1 hv hw hd⟩

private theorem eval_namedApp (e : Fin 2 → V) :
    Semiformula.Evalbm V e namedProvability ↔
      FinitePAProof.Provable (encodePremises (e 0)) (encodeFormula (e 1)) := namedProvability_exact e

/-- The exact base instance of (ded), universally closed before taking
the proof quotation. -/
theorem baseDeductionPA : 𝗣𝗔 ⊢ baseDeductionSentence := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁))
    (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M _ _
  simp [baseDeductionSentence,models_iff,namedImpGraph,eval_namedApp]
  intro K v w hk _hK hv _hw
  exact namedBaseDeduction_model K v w hk (encodeFormula_closed_shift hv)

/-- A single fixed external natural code, not a successively generated
proof-code family. The derivation chosen here is quoted by the actual
native checker bridge. -/
def baseDeductionProofCode : Nat :=
  let b : 𝗣𝗔 ⊢! baseDeductionSentence := Classical.choice baseDeductionPA
  ⌜b⌝

theorem baseDeductionProofCode_ok :
    (𝗣𝗔 : ArithmeticTheory).Proof (baseDeductionProofCode : V) (⌜baseDeductionSentence⌝ : V) := by
  let b : 𝗣𝗔 ⊢! baseDeductionSentence := Classical.choice baseDeductionPA
  change (𝗣𝗔 : ArithmeticTheory).Proof (↑(⌜b⌝ : Nat) : V) (⌜baseDeductionSentence⌝ : V)
  rw [coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ) b]
  exact proof_of_quote_proof (V:=V) b

end
end PropSnd.NumeralRule.NamedEncode
