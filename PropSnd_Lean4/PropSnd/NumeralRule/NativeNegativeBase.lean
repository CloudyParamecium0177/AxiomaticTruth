import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.NativeFixedNormalizeInstance
import PropSnd.NumeralRule.Internal
import PropSnd.NumeralRule.FinitePAMonotone

namespace PropSnd.NumeralRule.NativeNegativeBase
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Definability PropSnd.Witness NamedEncode NativeAbstraction
open NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def rejectMatrix (K p : V) : V :=
  qf 3 ![variableTerm 0,num K,num p] NativeCheckedRejection.rejectProof.val

private theorem matrix_sent (K p : V) : Sent (allQ 0 (rejectMatrix K p)) := by
  apply sent_all
  intro x r hx
  apply replace_qf_fixed
  intro i
  fin_cases i
  · simp [Ne.symm hx]
  · simp
  · simp

private theorem replace_slot0 (r : V) (a : Fin n → V) (φ : Semisentence ℒₒᵣ n) :
    replace 0 r (qf 3 a φ) = qf 3 (fun i => replaceTerm 0 r (a i)) φ := by
  apply replace_qf_slot
  intro m
  exact_mod_cast (by omega : (0:ℕ) ≠ 3 + m)

theorem rejectMatrix_instance (K p d : V) :
    replace 0 (num d) (rejectMatrix K p) =
      qf 3 ![num d,num K,num p] NativeCheckedRejection.rejectProof.val := by
  rw [rejectMatrix,replace_slot0]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem literal_zero (K p : V) :
    Internal.atCode namedProvability 0 K p = qf 3 ![num K,num p] (stage namedProvability 0) := by
  rw [Internal.atCode,Internal.template_zero,replace_slot0]
  congr 1
  funext i
  fin_cases i <;> simp

def terminalTemplate : Semisentence ℒₒᵣ 2 :=
    (∀' normalFormula NativeCheckedRejection.rejectProof.val) ➝ ∼normalFormula (stage namedProvability 0)

theorem terminal_template_PA : (𝗣𝗔 : ArithmeticTheory) ⊢ (∀' ∀' terminalTemplate) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] (∀' ∀' terminalTemplate)
  simp [terminalTemplate]
  intro p K h
  have h1 : ∀ d, Semiformula.Evalbm M ![d,K,p] NativeCheckedRejection.rejectProof.val := by
    intro d
    exact (normalFormula_eval _ _).mp (h d)
  have h2 := (NativeCheckedRejection.rejectAll_named_not K p).mp h1
  intro hs
  exact h2 ((eval_stage namedProvability 0 K p).mp ((normalFormula_eval _ _).mp hs)).2

private theorem matrix_native (K p : V) :
    encodeFormula (allQ 0 (rejectMatrix K p)) =
    (Bootstrapping.Semiformula.subst ![SNum K,SNum p]
      (⌜∀' normalFormula NativeCheckedRejection.rejectProof.val⌝ :
        Bootstrapping.Semiformula V ℒₒᵣ 2)).val := by
  have e := encode_qf_captured (V:=V) 3 NativeCheckedRejection.rejectProof.val
    ![variableTerm 0,num K,num p] [0] (Bootstrapping.SemitermVec.q (L:=ℒₒᵣ) (![SNum K,SNum p] : Bootstrapping.SemitermVec V ℒₒᵣ 2 0))
    (by
      intro i
      fin_cases i
      · exact Or.inr ⟨0,by simp [bname],rfl⟩
      · exact Or.inl ⟨K,rfl⟩
      · exact Or.inl ⟨p,rfl⟩)
    (by
      intro i
      fin_cases i
      · simp [capTerm,Bootstrapping.Semiterm.bvar]
      · change termBShift ℒₒᵣ (SNum K).val = capTerm 0 [0] (encodeTerm (Code.num K))
        simp [encode_numeral,SNum]
      · change termBShift ℒₒᵣ (SNum p).val = capTerm 0 [0] (encodeTerm (Code.num p))
        simp [encode_numeral,SNum])
  change abstractFree 0 0 (encodeFormula (rejectMatrix K p)) = _ at e
  have e' : encodeFormula (allQ 0 (rejectMatrix K p)) =
      qqAll (abstractFree 0 0 (encodeFormula (rejectMatrix K p))) := by
    simp [encodeFormula,formulaPair_allQ]
  rw [e',e]
  simp

theorem terminal_native (K p : V) : (𝗣𝗔 : ArithmeticTheory).Provable
    (encodeFormula (imp (allQ 0 (rejectMatrix K p)) (neg (Internal.atCode namedProvability 0 K p)))) := by
  have ht : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
    (⌜∀' ∀' terminalTemplate⌝ : Bootstrapping.Semiformula V ℒₒᵣ 0) :=
    (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔) (σ:=∀' ∀' terminalTemplate)).mpr ⟨⌜terminal_template_PA.get⌝,proof_of_quote_proof _⟩
  have ht' : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
    ∀' ∀' (⌜terminalTemplate⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2) := by simpa using ht
  have hp := (tprovable_iff_provable (V:=V) (L:=ℒₒᵣ) (T:=𝗣𝗔)).mp (TProof.specialize₂! ht' (SNum K) (SNum p))
  have e := encode_qf_successor 3 ![K,p] (stage namedProvability 0)
  have ev : (fun i => Code.num (![K,p] i)) = ![Code.num K,Code.num p] := by
    funext i
    fin_cases i <;> rfl
  rw [ev] at e
  have e' : encodeFormula (Internal.atCode namedProvability 0 K p) =
      (Bootstrapping.Semiformula.subst ![SNum K,SNum p]
        (⌜normalFormula (stage namedProvability 0)⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2)).val := by
    rw [literal_zero,e]
    rfl
  rw [encode_imp,(encode_signed (allQ 0 (rejectMatrix K p))).2.2, matrix_native]
  have hen : encodeFormula (neg (Internal.atCode namedProvability 0 K p)) =
      Bootstrapping.neg ℒₒᵣ (encodeFormula (Internal.atCode namedProvability 0 K p)) := by
    rw [←(encode_signed (Internal.atCode namedProvability 0 K p)).2.2]
    simp [encodeFormula,formulaPair_neg]
  rw [hen,e']
  simp only [LCWQIsoGödelQuote.all, Bootstrapping.Semiformula.substs_all,
    Bootstrapping.Semiformula.val_all]
  let qv := Bootstrapping.SemitermVec.q (L:=ℒₒᵣ) (![SNum K,SNum p] : Bootstrapping.SemitermVec V ℒₒᵣ 2 0)
  let B : Bootstrapping.Semiformula V ℒₒᵣ 1 :=
    Bootstrapping.Semiformula.subst qv ⌜normalFormula NativeCheckedRejection.rejectProof.val⌝
  rw [neg_all B.isSemiformula.isUFormula]
  simpa [terminalTemplate, Bootstrapping.Semiformula.imp_def, B, qv] using hp

/-- First negative step for the actual chosen checker: the closed literal
negation of its level-zero template is in level one, with a specified matrix. -/
theorem negativeZero (K p : V) (h : ¬ Semiformula.Evalbm V ![K,p] namedProvability) :
    Semiformula.Evalbm V ![K,neg (Internal.atCode namedProvability 0 K p)] (stage namedProvability 1) := by
  apply (eval_stage _ 1 _ _).mpr
  exact Or.inr ⟨sentNeg _ (Internal.sent_atCode _ _ _ _),rejectMatrix K p,matrix_sent K p,
    fun d => ⟨sentInstance (matrix_sent K p) d, by
      dsimp only
      rw [namedProvability_exact, rejectMatrix_instance]
      obtain ⟨i,hi⟩ := rejection_literal_instance d K p (fun hd => h ((namedProvability_exact _).mpr ⟨d,hd⟩))
      exact ⟨i, FinitePAProof.native_PA_proof_in_extension hi⟩⟩, by
      dsimp only
      rw [namedProvability_exact]
      obtain ⟨i,hi⟩ := terminal_native K p
      exact ⟨i,FinitePAProof.native_PA_proof_in_extension hi⟩⟩

def negativeZeroP : Program :=
  .neg (.call (Internal.atProgram namedProvability) (.pair .zero .arg))

def negativeZeroGraph : Semisentence ℒₒᵣ 3 := binaryApp negativeZeroP

def negativeZeroSentence : Sentence ℒₒᵣ :=
  “∀ K p, !sentenceDef p ∧ ¬!(stage namedProvability 0) K p →
    ∃ q, !negativeZeroGraph q K p ∧ !(stage namedProvability 1) K q”

theorem paNegativeZero : (𝗣𝗔 : ArithmeticTheory) ⊢ negativeZeroSentence := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [negativeZeroSentence,models_iff]

  intro K p hs hn
  have e0 : (fun i => FirstOrder.Semiterm.val (standardModel M) ![p,K] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 2), #0] i)) = ![K,p] := by
    funext i
    fin_cases i <;> rfl
  rw [e0] at hn
  have he : ¬Semiformula.Evalbm M ![K,p] namedProvability := fun he =>
    hn ((eval_stage namedProvability 0 K p).mpr ⟨hs,he⟩)
  let q := Code.neg (Internal.atCode namedProvability 0 K p)
  have e1 : (fun i => FirstOrder.Semiterm.val (standardModel M) ![q,p,K] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 3), #2, #1] i)) = ![q,K,p] := by
    funext i
    fin_cases i <;> rfl
  have e2 : (fun i => FirstOrder.Semiterm.val (standardModel M) ![q,p,K] Empty.elim
      (![ (#2 : ClosedSemiterm ℒₒᵣ 3), #0] i)) = ![K,q] := by
    funext i
    fin_cases i <;> rfl
  refine ⟨q, ?_, ?_⟩
  · rw [e1]
    change Semiformula.Evalbm M ![q,K,p] negativeZeroGraph
    simp [negativeZeroGraph,negativeZeroP,q]
  · rw [e2]
    exact negativeZero K p he

end
end PropSnd.NumeralRule.NativeNegativeBase
