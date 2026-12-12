import PropSnd.NumeralRule.PositiveHistoryD3NativeStep
import PropSnd.NumeralRule.PositiveHistoryD3LiteralInstance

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
noncomputable local instance d3NativeInductionDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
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

private def d3CodeRaw (g i K P : V) : V :=
  let k2 := termBShift ℒₒᵣ (termBShift ℒₒᵣ (successorNumeral K))
  let i2 := termBShift ℒₒᵣ (termBShift ℒₒᵣ (successorNumeral i))
  let G := Bootstrapping.subst ℒₒᵣ ((^#0) ∷ i2 ∷ k2 ∷ (^#1) ∷ 0) g
  let A := abstractFree 0 0 (encodeFormula P)
  let P₀ := Bootstrapping.subst ℒₒᵣ ((^#0) ∷ 0) A
  let P₁ := Bootstrapping.subst ℒₒᵣ ((^#1) ∷ 0) A
  qqAll (qqAll (Bootstrapping.imp ℒₒᵣ G (Bootstrapping.imp ℒₒᵣ P₁ P₀)))

private abbrev d3QuoteCode : V := (⌜normalFormula d3AtGraph⌝ : F V 4).val
private def d3Code (i K : V) : V :=
  d3CodeRaw d3QuoteCode i K (Internal.template vectorNamedProvability i K)

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
private theorem d3Code_exact (i K : V) : d3Code i K = (d3Open i K).val := by
  simp [d3Code,d3CodeRaw,d3Open,d3OpenBody,oneMatrix,SNum,
    Bootstrapping.Semiformula.imp_def,Bootstrapping.Semiterm.bvar,Bootstrapping.imp]

set_option maxHeartbeats 1000000 in
private instance d3CodeRawDefinable : Language.DefinableFunction₄ ℒₒᵣ (d3CodeRaw : V → V → V → V → V) := by
  letI : Language.DefinableFunction₁ ℒₒᵣ (successorNumeral : V → V) := fromSigma
  letI : Language.DefinableFunction₁ ℒₒᵣ (termBShift ℒₒᵣ : V → V) := fromSigma
  letI : Language.DefinableFunction₂ ℒₒᵣ (Bootstrapping.subst ℒₒᵣ : V → V → V) := fromSigma
  letI : Language.DefinableFunction₂ ℒₒᵣ (Bootstrapping.imp ℒₒᵣ : V → V → V) := fromSigma
  letI : Language.DefinableFunction₃ ℒₒᵣ (abstractFree : V → V → V → V) := fromSigma
  letI : Language.DefinableFunction₁ ℒₒᵣ (encodeFormula : V → V) := fromSigma
  letI : Language.DefinableFunction₁ ℒₒᵣ (qqAll : V → V) := fromSigma
  unfold d3CodeRaw
  arith_def

theorem native_d3Open_all (i K : V) : (𝗣𝗔 : ArithmeticTheory).Provable (d3Open i K).val := by
  have hCode (i : V) : (𝗣𝗔 : ArithmeticTheory).Provable (d3Code i K) ↔ 𝓣open ⊢ d3Open i K := by
    rw [d3Code_exact]
    exact (tprovable_iff_provable (V:=V) (L:=ℒₒᵣ) (T:=𝗣𝗔)).symm
  have h (i : V) : (𝗣𝗔 : ArithmeticTheory).Provable (d3Code i K) := by
    induction i using paInd
    · letI : Language.DefinableFunction₂ ℒₒᵣ
          (Internal.template vectorNamedProvability : V → V → V) := fromSigma
      letI : Language.DefinablePred ℒₒᵣ ((𝗣𝗔 : ArithmeticTheory).Provable (V:=V)) := fromSigma
      have ht : Language.DefinableFunction₁ ℒₒᵣ (fun i : V => Internal.template vectorNamedProvability i K) :=
        Language.DefinableFunction₂.comp (F := Internal.template vectorNamedProvability)
          (Language.DefinableFunction.projection 0) (Language.DefinableFunction.const K)
      have hc : Language.DefinableFunction₁ ℒₒᵣ (fun i : V => d3Code i K) :=
        Language.DefinableFunction₄.comp (F := d3CodeRaw)
          (Language.DefinableFunction.const d3QuoteCode) (Language.DefinableFunction.projection 0)
          (Language.DefinableFunction.const K) ht
      exact Language.DefinablePred.comp (P := (𝗣𝗔 : ArithmeticTheory).Provable) hc
    case z => exact (hCode _).mpr (native_d3Open_zero K)
    case step i ih => exact (hCode _).mpr (native_d3Open_step i K ((hCode _).mp ih))
  simpa only [d3Code_exact] using h i

/-- The actual checker accepts the original named literal D3 implication
at any internally coded rank, without an assumed prefix or truth predicate. -/
theorem native_d3Literal_all (i K p : V) :
    let q := Internal.atCode vectorNamedProvability i K p
    (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula
      (Code.imp q (Internal.atCode vectorNamedProvability i K q))) :=
  native_d3Open_literal i K p
    ((tprovable_iff_provable (V:=V) (L:=ℒₒᵣ) (T:=𝗣𝗔)).mpr (native_d3Open_all i K))

end
end PropSnd.NumeralRule.PositiveHistory
