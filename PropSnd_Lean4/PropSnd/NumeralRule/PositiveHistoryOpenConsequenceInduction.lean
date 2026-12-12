import PropSnd.NumeralRule.PositiveHistoryOpenConsequenceZero

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness PropSnd.Definability
open PropSnd.NumeralRule.NamedEncode PropSnd.NumeralRule.WitnessVectorBase
open NativeAbstraction NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance openConsequenceInductionDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n

private instance succNumDefinable : 𝚺₁-Function₁ (successorNumeral : V → V) :=
  succNum_defined.to_definable

private def templateGraph : 𝚺₁.Semisentence 3 :=
  .mkSigma “x i K. ∃ t, !pairDef t i K ∧ !(Internal.templateProgram vectorNamedProvability).graph x t”

private instance vectorTemplateDefinable :
    𝚺₁-Function₂ (Internal.template vectorNamedProvability : V → V → V) :=
  (show 𝚺₁-Function₂ (Internal.template vectorNamedProvability : V → V → V) via templateGraph from
    .mk fun v => by
      simp [templateGraph,Internal.template,(Program.impl (V:=V)
        (Internal.templateProgram vectorNamedProvability)).spec.iff]).to_definable

private def conseqRaw (cB cS cG K P : V) : V :=
  let k3 := termBShift ℒₒᵣ (termBShift ℒₒᵣ (termBShift ℒₒᵣ (successorNumeral K)))
  let B := Bootstrapping.subst ℒₒᵣ (k3 ∷ (^#2) ∷ 0)
    cB
  let S := Bootstrapping.subst ℒₒᵣ ((^#1) ∷ 0)
    cS
  let G := Bootstrapping.subst ℒₒᵣ ((^#2) ∷ (^#0) ∷ (^#1) ∷ 0)
    cG
  let A := abstractFree 0 0 (encodeFormula P)
  let P₀ := Bootstrapping.subst ℒₒᵣ ((^#0) ∷ 0) A
  let P₁ := Bootstrapping.subst ℒₒᵣ ((^#1) ∷ 0) A
  let body := Bootstrapping.imp ℒₒᵣ B
    (Bootstrapping.imp ℒₒᵣ S (Bootstrapping.imp ℒₒᵣ G (Bootstrapping.imp ℒₒᵣ P₀ P₁)))
  qqAll (qqAll (qqAll body))

private def conseqCode (K P : V) : V :=
  conseqRaw (⌜normalFormula vectorNamedProvability⌝ : F V 2).val
    (⌜normalFormula sentenceDef⌝ : F V 1).val
    (⌜normalFormula vectorImpGraph⌝ : F V 3).val K P

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
private theorem conseqCode_exact (K P : V) : conseqCode K P = (openConsequence K P).val := by
  simp [conseqCode,conseqRaw,openConsequence,openConsequenceBody,oneMatrix,SNum,
    Bootstrapping.Semiformula.imp_def,Bootstrapping.Semiterm.bvar,Bootstrapping.imp]

set_option maxHeartbeats 1000000 in
private instance conseqRawDefinable : Language.DefinableFunction₅ ℒₒᵣ (conseqRaw : V → V → V → V → V → V) := by
  letI : Language.DefinableFunction₁ ℒₒᵣ (successorNumeral : V → V) := fromSigma
  letI : Language.DefinableFunction₁ ℒₒᵣ (termBShift ℒₒᵣ : V → V) := fromSigma
  letI : Language.DefinableFunction₂ ℒₒᵣ (Bootstrapping.subst ℒₒᵣ : V → V → V) := fromSigma
  letI : Language.DefinableFunction₂ ℒₒᵣ (Bootstrapping.imp ℒₒᵣ : V → V → V) := fromSigma
  letI : Language.DefinableFunction₃ ℒₒᵣ (abstractFree : V → V → V → V) := fromSigma
  letI : Language.DefinableFunction₁ ℒₒᵣ (encodeFormula : V → V) := fromSigma
  letI : Language.DefinableFunction₁ ℒₒᵣ (qqAll : V → V) := fromSigma
  unfold conseqRaw
  arith_def

private instance conseqCodeDefinable : Language.DefinableFunction₂ ℒₒᵣ (conseqCode : V → V → V) :=
  Language.DefinableFunction₅.comp (F := conseqRaw)
    (Language.DefinableFunction.const (⌜normalFormula vectorNamedProvability⌝ : F V 2).val)
    (Language.DefinableFunction.const (⌜normalFormula sentenceDef⌝ : F V 1).val)
    (Language.DefinableFunction.const (⌜normalFormula vectorImpGraph⌝ : F V 3).val)
    (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1)

/-- Existence of an actual PA checker proof for the universal open
ordinary-consequence law, at every internal rank. The induction is PA
induction on the pure arithmetic checker predicate, not source induction
on the truth predicate. No executable proof-output claim is made. -/
theorem native_open_consequence_all (i K : V) :
    (𝗣𝗔 : ArithmeticTheory).Provable
      (openConsequence K (Internal.template vectorNamedProvability i K)).val := by
  have H (i : V) : (𝗣𝗔 : ArithmeticTheory).Provable (conseqCode K (Internal.template vectorNamedProvability i K)) ↔
      𝓣open ⊢ openConsequence K (Internal.template vectorNamedProvability i K) := by
    rw [conseqCode_exact]
    exact (tprovable_iff_provable (V:=V) (L:=ℒₒᵣ) (T:=𝗣𝗔)).symm
  have cert (i : V) : (𝗣𝗔 : ArithmeticTheory).Provable
      (conseqCode K (Internal.template vectorNamedProvability i K)) := by
    induction i using paInd
    · letI : Language.DefinableFunction₂ ℒₒᵣ
          (Internal.template vectorNamedProvability : V → V → V) := fromSigma
      letI : Language.DefinablePred ℒₒᵣ ((𝗣𝗔 : ArithmeticTheory).Provable (V:=V)) := fromSigma
      have ht : Language.DefinableFunction₁ ℒₒᵣ (fun i : V => Internal.template vectorNamedProvability i K) :=
        Language.DefinableFunction₂.comp (F := Internal.template vectorNamedProvability)
          (Language.DefinableFunction.projection 0) (Language.DefinableFunction.const K)
      have hc : Language.DefinableFunction₁ ℒₒᵣ
          (fun i : V => conseqCode K (Internal.template vectorNamedProvability i K)) :=
        Language.DefinableFunction₂.comp (F := conseqCode) (Language.DefinableFunction.const K) ht
      exact Language.DefinablePred.comp (P := (𝗣𝗔 : ArithmeticTheory).Provable) hc
    case z => exact (H _).mpr (native_open_consequence_zero K)
    case step i hi => exact (H _).mpr (native_open_consequence_step i K ((H _).mp hi))
  simpa only [conseqCode_exact] using cert i

end
end PropSnd.NumeralRule.PositiveHistory
