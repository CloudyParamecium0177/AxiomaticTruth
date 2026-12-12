import TruthLib.RigidityArithmeticUpperCutTableLeaf
import TruthLib.RigidityArithmeticUpperSatProofBase
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open SatBlock
set_option linter.style.haveILetI false
set_option maxHeartbeats 750000
set_option maxRecDepth 1200

private noncomputable def cutZeroStandardRel {k : ℕ} : L.Rel k → Semiformula.Operator ℒₒᵣ k
  | .inl .eq => ⟨cutEqFormula⟩
  | .inl .lt => ⟨cutLtFormula⟩
  | .inr .sat => ⟨satZeroStandard⟩

private noncomputable def cutZeroStandardFunc {k : ℕ} : L.Func k → Semiformula.Operator ℒₒᵣ (k+1)
  | .inl .zero => ⟨cutZeroFormula⟩
  | .inl .one => ⟨cutOneFormula⟩
  | .inl .add => ⟨cutAddFormula⟩
  | .inl .mul => ⟨cutMulFormula⟩
  | .inr .cutoff => ⟨cutZeroFormula⟩

private noncomputable def cutZeroStandardTranslation (T : ArithmeticTheory) [𝗘𝗤 ℒₒᵣ ⪯ T] :
    DirectTranslation T L where
  domain := ⟨cutDomainFormula⟩
  rel := cutZeroStandardRel
  func := cutZeroStandardFunc
  domain_nonempty := by
    apply Theory.Proof.complete_on_eq_models.{_,0}
    intro W _ _ _ _
    rw [DirectTranslation.models_domainNonempty_iff]
    exact ⟨Classical.choice (inferInstance : Nonempty W),by simp [Semiformula.Operator.val,cutDomainFormula]⟩
  func_defined f := by
    apply Theory.Proof.complete_on_eq_models.{_,0}
    intro W _ _ _ _
    rw [DirectTranslation.models_funcDefined_iff]
    intro e _
    rcases f with (f | f)
    · cases f <;> simp [cutZeroStandardFunc,cutDomainFormula,cutZeroFormula,cutOneFormula,cutAddFormula,cutMulFormula,
        Semiformula.Operator.val,Semiformula.Operator.Eq.sentence_eq,existsUnique_eq]
    · cases f
      simp [cutZeroStandardFunc,cutDomainFormula,cutZeroFormula,Semiformula.Operator.val,Semiformula.Operator.Eq.sentence_eq,existsUnique_eq]
  preserve_eq := by
    apply Theory.Proof.complete_on_eq_models.{_,0}
    intro W _ _ _ _
    rw [DirectTranslation.models_preserveEq_iff]
    simp [cutZeroStandardRel,cutDomainFormula,cutEqFormula,Semiformula.Operator.val,Semiformula.Operator.Eq.sentence_eq]

local notation "zπ" => cutZeroStandardTranslation (𝗣𝗔 : ArithmeticTheory)

private theorem cutZero_isTableOf :
    IsTableOf (zπ) (cutInterpretationTable (0:M)) where
  domain := cutInterpretationTable_domain _
  rel := by
    intro k r
    rw [tableRel,quote_rel_def]
    rcases r with r|r
    · cases r
      · exact cutInterpretationTable_eq _
      · change ((cutInterpretationTable (0:M)).[1]).[⟪(2:M),((1:ℕ):M)⟫] = (⌜cutLtFormula⌝ : M)
        rw [Nat.cast_one,cutInterpretationTable_lt]
    · cases r
      change ((cutInterpretationTable (0:M)).[1]).[⟪(2:M),2⟫] = (⌜satZeroStandard⌝ : M)
      rw [cutInterpretationTable_sat,satSemiformula_val,satCode_zero_quote]
  func := by
    intro k f
    rw [tableFunc,quote_func_def]
    rcases f with f|f
    · cases f
      · exact cutInterpretationTable_zero _
      · change ((cutInterpretationTable (0:M)).[2]).[⟪(0:M),((1:ℕ):M)⟫] = (⌜cutOneFormula⌝ : M)
        rw [Nat.cast_one,cutInterpretationTable_one]
      · exact cutInterpretationTable_add _
      · change ((cutInterpretationTable (0:M)).[2]).[⟪(2:M),((1:ℕ):M)⟫] = (⌜cutMulFormula⌝ : M)
        rw [Nat.cast_one,cutInterpretationTable_mul]
    · cases f
      change ((cutInterpretationTable (0:M)).[2]).[⟪(0:M),2⟫] = (⌜cutZeroFormula⌝ : M)
      rw [cutInterpretationTable_cutoff,cutConstantGraph_literal]
      have h0 : (⌜(‘0’ : ClosedSemiterm ℒₒᵣ 1)⌝ : M) = numeral 0 := by
        rw [Semiterm.empty_quote_eq]
        exact congrArg (fun t : Bootstrapping.Semiterm M ℒₒᵣ 1 => t.val)
          (Semiterm.empty_typed_quote_numeral_eq_numeral (V := M) (n := 1) 0)
      change _ = ((⌜(#0 : ClosedSemiterm ℒₒᵣ 1)⌝ : M) ^= (⌜(‘0’ : ClosedSemiterm ℒₒᵣ 1)⌝ : M))
      rw [h0]
      rfl

theorem cutTable_EQ_PA {p : M} (hp : p ∈ (𝗘𝗤 L).Δ₁Class) :
    Provable (𝗣𝗔 : ArithmeticTheory) (cutTableTranslate 0 p) := by
  obtain ⟨φ,hφ,rfl⟩ := mixed_EQ_code hp
  rw [cutTableTranslate,(cutZero_isTableOf (M:=M)).translate_quote_sentence φ]
  apply internalize_provability
  apply Theory.Proof.complete_on_eq_models.{_,0}
  intro W _ _ _ _
  exact DirectTranslation.models_translate_of_mem hφ

end TruthLib.RigidityArithmeticUpper.CutLanguage
