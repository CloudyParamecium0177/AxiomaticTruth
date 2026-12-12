import TruthLib.RigidityArithmeticUpperCutInternalTable
import AlphaCentauri.Bootstrapping.Interpretability.ValueLemma
import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.Provable

namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

private noncomputable def cutStandardRel {k : ℕ} : L.Rel k → Semiformula.Operator ℒₒᵣ k
  | .inl .eq => ⟨cutEqFormula⟩
  | .inl .lt => ⟨cutLtFormula⟩
  | .inr .sat => ⟨⊤⟩

private noncomputable def cutStandardFunc {k : ℕ} : L.Func k → Semiformula.Operator ℒₒᵣ (k+1)
  | .inl .zero => ⟨cutZeroFormula⟩
  | .inl .one => ⟨cutOneFormula⟩
  | .inl .add => ⟨cutAddFormula⟩
  | .inl .mul => ⟨cutMulFormula⟩
  | .inr .cutoff => ⟨cutZeroFormula⟩

private noncomputable def cutStandardTranslation (T : ArithmeticTheory) [𝗘𝗤 ℒₒᵣ ⪯ T] :
    DirectTranslation T L where
  domain := ⟨cutDomainFormula⟩
  rel := cutStandardRel
  func := cutStandardFunc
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
    · cases f <;> simp [cutStandardFunc,cutDomainFormula,cutZeroFormula,cutOneFormula,cutAddFormula,cutMulFormula,
        Semiformula.Operator.val,Semiformula.Operator.Eq.sentence_eq,existsUnique_eq]
    · cases f
      simp [cutStandardFunc,cutDomainFormula,cutZeroFormula,Semiformula.Operator.val,Semiformula.Operator.Eq.sentence_eq,existsUnique_eq]
  preserve_eq := by
    apply Theory.Proof.complete_on_eq_models.{_,0}
    intro W _ _ _ _
    rw [DirectTranslation.models_preserveEq_iff]
    simp [cutStandardRel,cutDomainFormula,cutEqFormula,Semiformula.Operator.val,Semiformula.Operator.Eq.sentence_eq]

end TruthLib.RigidityArithmeticUpper.CutLanguage

namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (T : ArithmeticTheory) [T.Δ₁] [𝗜𝚺₁ ⪯ T]
local notation "DT" => (⌜cutDomainFormula⌝ : Semiformula M ℒₒᵣ 1)

private def paramCutExists : ArithmeticSemisentence 1 := “a. ⊤ → ∃ y, ⊤ ∧ y = a”
private def paramCutUnique : ArithmeticSemisentence 1 :=
  “a. ∀ z y, (⊤ ∧ (⊤ ∧ (⊤ ∧ (y = a ∧ z = a)))) → y = z”
private def paramCutCongr : ArithmeticSemisentence 1 :=
  “a. ∀ z y, (y = z ∧ ⊤) → y = a → z = a”

theorem cutParam_exists (a : M) :
    T.internalize M ⊢ funcExistsBody DT (cutConstantGraph a) := by
  have h := tprovable_subst_of_models (T := T) (φ := paramCutExists) (by
    intro W _ _ e
    simp [paramCutExists]) ![𝕹 a]
  simpa [paramCutExists,funcExistsBody,cutDomainFormula,cutConstantGraph,Matrix.conj,
    Semiformula.substs_substs,SemitermVec.q] using h

theorem cutParam_unique (a : M) :
    T.internalize M ⊢ ∀¹ (∀¹ funcUniqueBody DT (cutConstantGraph a)) := by
  have h := tprovable_subst_of_models (T := T) (φ := paramCutUnique) (by
    intro W _ _ e
    simp [paramCutUnique]) ![𝕹 a]
  simpa [paramCutUnique,funcUniqueBody,cutDomainFormula,cutConstantGraph,Matrix.conj,
    Semiformula.substs_substs,SemitermVec.q,Semiformula.substs_equal] using h

theorem cutParam_congr (a : M) :
    T.internalize M ⊢ ∀¹ (∀¹ funcCongrBody (cutConstantGraph a)) := by
  have h := tprovable_subst_of_models (T := T) (φ := paramCutCongr) (by
    intro W _ _ e
    simp [paramCutCongr]) ![𝕹 a]
  simpa [paramCutCongr,funcCongrBody,cutConstantGraph,Matrix.conj,Matrix.vecHead,Matrix.vecTail,
    Semiformula.substs_substs,SemitermVec.q,Semiformula.substs_equal] using h

end TruthLib.RigidityArithmeticUpper.CutLanguage

namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (T : ArithmeticTheory) [T.Δ₁] [𝗜𝚺₁ ⪯ T]

local notation "π" => cutStandardTranslation T

private def cutOldFunc {k : ℕ} (F : (ℒₒᵣ).Func k) : L.Func k := .inl F

private def cutNewFunc : L.Func 0 := .inr .cutoff

omit [T.Δ₁] in
private theorem ordinaryFuncRow (a : M) {k : ℕ} (F : (ℒₒᵣ).Func k) :
    tableFunc (cutInterpretationTable a) (k:M) (⌜cutOldFunc F⌝ : M) =
      ⌜((π).func (.inl F)).sentence⌝ := by
  cases F
  · rw [tableFunc,quote_func_def]
    change _ = (⌜cutZeroFormula⌝ : M)
    exact cutInterpretationTable_zero a
  · rw [tableFunc,quote_func_def]
    change _ = (⌜cutOneFormula⌝ : M)
    have hc : (Encodable.encode (cutOldFunc Language.ORing.Func.one) : M) = 1 := Nat.cast_one
    rw [hc]
    exact cutInterpretationTable_one a
  · rw [tableFunc,quote_func_def]
    change _ = (⌜cutAddFormula⌝ : M)
    exact cutInterpretationTable_add a
  · rw [tableFunc,quote_func_def]
    change _ = (⌜cutMulFormula⌝ : M)
    have hc : (Encodable.encode (cutOldFunc Language.ORing.Func.mul) : M) = 1 := Nat.cast_one
    rw [hc]
    exact cutInterpretationTable_mul a

private theorem cutTable_qqAlls_one (p : M) :
    qqAlls p (1:M) = (^∀ p) := by
  conv_lhs => arg 2; rw [←zero_add (1:M)]
  rw [qqAlls_succ',qqAlls_zero]

theorem cutInterpretationTable_sound (a : M) :
    IsTranslationTable L T (cutInterpretationTable a) where
  toIsTable := cutInterpretationTable_typed a
  exs_domain := by
    have h := internalize_provability (V:=M) (π).domain_nonempty
    rw [Sentence.quote_ex,operator_bvar_eq_sentence] at h
    rw [tableDomain,cutInterpretationTable_domain]
    exact h
  func_exists hf := by
    obtain ⟨k,F,rfl,rfl⟩ := (symbolsStandard (M:=M)).2 _ _ hf
    let D : Semiformula M ℒₒᵣ 1 := ⌜cutDomainFormula⌝
    have hd : D.val = tableDomain (cutInterpretationTable a) := by
      rw [tableDomain,cutInterpretationTable_domain]; rfl
    rcases F with F|F
    · let G : Semiformula M ℒₒᵣ (k+1) := ⌜((π).func (.inl F)).sentence⌝
      change Provable T (qqAlls (funcExistsCode ℒₒᵣ (cutInterpretationTable a) (k:M) (⌜cutOldFunc F⌝ : M)) (k:M))
      rw [←funcExistsBody_val D hd G (ordinaryFuncRow T a F).symm]
      change Provable T (qqAlls (funcExistsBody (⌜(π).domain.sentence⌝ : Semiformula M ℒₒᵣ 1)
          (⌜((π).func (cutOldFunc F)).sentence⌝ : Semiformula M ℒₒᵣ (k+1))).val (k:M))
      rw [←quote_funcExistsSent (π) (cutOldFunc F)]
      have h := internalize_provability (V:=M) (funcExists_external π (cutOldFunc F))
      rwa [quote_allClosure_semisentence] at h
    · cases F
      rw [←funcExistsBody_val D hd (cutConstantGraph a)
        (by
          change (cutConstantGraph a).val = tableFunc (cutInterpretationTable a) (0:ℕ) (⌜cutNewFunc⌝ : M)
          rw [tableFunc,quote_func_def]
          change (cutConstantGraph a).val = (cutInterpretationTable a).[2].[⟪(0:M),2⟫]
          exact (cutInterpretationTable_cutoff a).symm),Nat.cast_zero,qqAlls_zero]
      exact tprovable_iff_provable.mp (cutParam_exists T a)
  func_unique hf := by
    obtain ⟨k,F,rfl,rfl⟩ := (symbolsStandard (M:=M)).2 _ _ hf
    let D : Semiformula M ℒₒᵣ 1 := ⌜cutDomainFormula⌝
    have hd : D.val = tableDomain (cutInterpretationTable a) := by
      rw [tableDomain,cutInterpretationTable_domain]; rfl
    rcases F with F|F
    · let G : Semiformula M ℒₒᵣ (k+1) := ⌜((π).func (.inl F)).sentence⌝
      change Provable T (qqAlls (funcUniqueCode ℒₒᵣ (cutInterpretationTable a) (k:M) (⌜cutOldFunc F⌝ : M)) ((k:M)+2))
      rw [←funcUniqueBody_val D hd G (ordinaryFuncRow T a F).symm]
      change Provable T (qqAlls (funcUniqueBody (⌜(π).domain.sentence⌝ : Semiformula M ℒₒᵣ 1)
          (⌜((π).func (cutOldFunc F)).sentence⌝ : Semiformula M ℒₒᵣ (k+1))).val ((k:M)+2))
      rw [←quote_uniqSent (π) (cutOldFunc F)]
      have h := internalize_provability (V:=M) (uniqSent_external π (cutOldFunc F))
      rwa [quote_allClosure_semisentence,Nat.cast_add,Nat.cast_ofNat] at h
    · cases F
      rw [←funcUniqueBody_val D hd (cutConstantGraph a)
        (by
          change (cutConstantGraph a).val = tableFunc (cutInterpretationTable a) (0:ℕ) (⌜cutNewFunc⌝ : M)
          rw [tableFunc,quote_func_def]
          change (cutConstantGraph a).val = (cutInterpretationTable a).[2].[⟪(0:M),2⟫]
          exact (cutInterpretationTable_cutoff a).symm)]
      have h := tprovable_iff_provable.mp (cutParam_unique T a)
      simpa [qqAlls_succ',show (2:M)=1+1 by norm_num,cutTable_qqAlls_one] using h
  func_congr hf := by
    obtain ⟨k,F,rfl,rfl⟩ := (symbolsStandard (M:=M)).2 _ _ hf
    rcases F with F|F
    · let G : Semiformula M ℒₒᵣ (k+1) := ⌜((π).func (.inl F)).sentence⌝
      change Provable T (qqAlls (funcCongrCode ℒₒᵣ (cutInterpretationTable a) (k:M) (⌜cutOldFunc F⌝ : M)) ((k:M)+1+((k:M)+1)))
      rw [←funcCongrBody_val G (ordinaryFuncRow T a F).symm]
      change Provable T (qqAlls (funcCongrBody (⌜((π).func (cutOldFunc F)).sentence⌝ :
          Semiformula M ℒₒᵣ (k+1))).val ((k:M)+1+((k:M)+1)))
      rw [←quote_congrSent (π) (cutOldFunc F)]
      have h := internalize_provability (V:=M) (congrSent_external π (cutOldFunc F))
      rwa [quote_allClosure_semisentence,Nat.cast_add,Nat.cast_succ] at h
    · cases F
      rw [←funcCongrBody_val (cutConstantGraph a)
        (by
          change (cutConstantGraph a).val = tableFunc (cutInterpretationTable a) (0:ℕ) (⌜cutNewFunc⌝ : M)
          rw [tableFunc,quote_func_def]
          change (cutConstantGraph a).val = (cutInterpretationTable a).[2].[⟪(0:M),2⟫]
          exact (cutInterpretationTable_cutoff a).symm)]
      have h := tprovable_iff_provable.mp (cutParam_congr T a)
      simpa [qqAlls_succ',show (2:M)=1+1 by norm_num,cutTable_qqAlls_one] using h
  preserve_eq := by
    let D : Semiformula M ℒₒᵣ 1 := ⌜cutDomainFormula⌝
    let E : Semiformula M ℒₒᵣ 2 := ⌜cutEqFormula⌝
    have hd : D.val = tableDomain (cutInterpretationTable a) := by
      rw [tableDomain,cutInterpretationTable_domain]; rfl
    have he : E.val = tableRel (cutInterpretationTable a) 2 (⌜(Language.Eq.eq : L.Rel 2)⌝ : M) := by
      rw [tableRel,quote_rel_def]
      change (⌜cutEqFormula⌝ : M) = (cutInterpretationTable a).[1].[⟪(2:M),0⟫]
      exact (cutInterpretationTable_eq a).symm
    rw [←preserveEqBody_val D hd E he]
    have hd' : D = ⌜(π).domain.sentence⌝ := rfl
    have he' : E = ⌜((π).rel (Language.Eq.eq : L.Rel 2)).sentence⌝ := rfl
    rw [hd',he',←quote_preserveEqSent]
    have h := internalize_provability (V:=M) (preserveEq_external π)
    rwa [quote_allClosure_semisentence] at h
end TruthLib.RigidityArithmeticUpper.CutLanguage

namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (T : ArithmeticTheory) [T.Δ₁] [𝗜𝚺₁ ⪯ T]

theorem cutTable_term_value (a : M) (hT : ∀ p ∈ T.Δ₁Class (V:=M), (ℒₒᵣ).IsSentence p)
    {t : M} (ht : IsSemiterm L 0 t) :
    Provable T (definesCode ℒₒᵣ (tableDomain (cutInterpretationTable a))
      (varEqual ℒₒᵣ L (cutInterpretationTable a) t)) := by
  let z := definesCode ℒₒᵣ (tableDomain (cutInterpretationTable a))
      (varEqual ℒₒᵣ L (cutInterpretationTable a) t)
  have hD := derivable_definesElement hT (cutInterpretationTable_sound T a) symbolsStandard ht
  change Derivable T (insert z (negDomSet ℒₒᵣ (tableDomain (cutInterpretationTable a)) t)) at hD
  have hz : IsFormula ℒₒᵣ z := hD.isFormulaSet z (by simp)
  have hbot {p : M} (hp : p ∈ negDomSet ℒₒᵣ (tableDomain (cutInterpretationTable a)) t) :
      p = (^⊥ : M) := by
    obtain ⟨i,_,rfl⟩ := mem_negDomSet_iff.mp hp
    rw [tableDomain,cutInterpretationTable_domain]
    change neg ℒₒᵣ (substs1 ℒₒᵣ (^&i) (^⊤ : M)) = ^⊥
    simp [substs1]
  have hs : IsFormulaSet ℒₒᵣ ({z} : M) := by simpa using hz
  have h₂ : Derivable T (insert (^⊥ : M) ({z} : M)) :=
    hD.wk (by simpa using hs) (by
      intro p hp
      rcases mem_bitInsert_iff.mp hp with rfl|hp
      · simp
      · simp [hbot hp])
  have h₁ : Derivable T (insert (^⊤ : M) ({z} : M)) :=
    Derivable.verum (by simpa using hs) (by simp)
  change Provable T z
  apply Derivable.toProvable
  simpa only [←singleton_eq_insert] using (Derivable.cut (^⊤ : M) h₁ (by simpa using h₂))

end TruthLib.RigidityArithmeticUpper.CutLanguage
