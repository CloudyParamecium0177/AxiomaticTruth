import PropSnd.NumeralRule.PositiveHistoryPositiveChecker
import PropSnd.NumeralRule.PositiveHistoryPositiveInherited

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance nativeD1DeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n

private def nativeNamed (p : V) : F V 0 := ⟨encodeFormula p,(encode_signed p).1⟩

open private body closedCritical from PropSnd.NumeralRule.Interpretation in
open private encode_or from PropSnd.NumeralRule.NativeFixedFormulaQuote in
private theorem native_d1_inherited {i K w : V}
    (h : (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula (Internal.atCode vectorNamedProvability i K w))) :
    (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula (Internal.atCode vectorNamedProvability (i+1) K w)) := by
  let b := vectorNamedProvability
  let p := Internal.atCode b i K w
  let q := exQ 1 (body b K w (variableTerm 1) (Internal.template b i K))
  have e : Internal.atCode b (i+1) K w = Code.or p q := by
    unfold Internal.atCode
    rw [Internal.template_succ,sub_or,closedCritical]
    rfl
  let P := nativeNamed p
  let Q := nativeNamed q
  have hp : 𝓣open ⊢ P :=
    (tprovable_iff_provable (V:=V) (L:=ℒₒᵣ) (T:=𝗣𝗔)).mpr h
  have hh : 𝓣open ⊢ P ⋎ Q := or₁! ⨀! hp
  rw [e,encode_or]
  exact (tprovable_iff_provable (V:=V) (L:=ℒₒᵣ) (T:=𝗣𝗔)).mp hh

open private replace_qf_zero map₂ from PropSnd.NumeralRule.Interpretation in
private theorem native_d1_zero (K w : V) (hw : Sent w)
    (h : (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula w)) :
    (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula (Internal.atCode vectorNamedProvability 0 K w)) := by
  let b := vectorNamedProvability
  obtain ⟨d,hd⟩ := h
  have hP : Semiformula.Evalbm V ![K,w] (stage b 0) :=
    (eval_stage b 0 K w).mpr
      ⟨hw,(vector_base_iff K w).mpr ⟨d,FinitePAProof.native_PA_proof_in_extension hd⟩⟩
  unfold Internal.atCode
  rw [Internal.template_zero,replace_qf_zero,map₂,sub_num,sub_variableTerm,if_pos rfl]
  exact vector_stageZero_positive_native K w hP

private def nativeAtGraph : 𝚺₁.Semisentence 4 :=
  .mkSigma “q i K w. ∃ kw a, !pairDef kw K w ∧ !pairDef a i kw ∧
    !(Internal.atProgram vectorNamedProvability).graph q a”

private instance nativeAtDefinable :
    𝚺₁-Function₃ (Internal.atCode vectorNamedProvability : V → V → V → V) :=
  (show 𝚺₁-Function₃ (Internal.atCode vectorNamedProvability : V → V → V → V) via nativeAtGraph from
    .mk fun v => by
      simp [nativeAtGraph,(Program.impl (V:=V)
        (Internal.atProgram vectorNamedProvability)).spec.iff]).to_definable

/-- Ordinary PA proof existence is preserved by the actual all-rank
named necessitation formula. The induction is arithmetical and concerns
the real Foundation proof checker, not the truth of the target. -/
theorem native_d1_all (i K w : V) (hw : Sent w)
    (h : (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula w)) :
    (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula (Internal.atCode vectorNamedProvability i K w)) := by
  induction i using paInd
  · letI : Language.DefinableFunction₃ ℒₒᵣ
        (Internal.atCode vectorNamedProvability : V → V → V → V) := fromSigma
    letI : Language.DefinableFunction₁ ℒₒᵣ (encodeFormula : V → V) := fromSigma
    letI : Language.DefinablePred ℒₒᵣ ((𝗣𝗔 : ArithmeticTheory).Provable (V:=V)) := fromSigma
    have ht : Language.DefinableFunction₁ ℒₒᵣ (fun i : V => Internal.atCode vectorNamedProvability i K w) :=
      Language.DefinableFunction₃.comp (F := Internal.atCode vectorNamedProvability)
        (Language.DefinableFunction.projection 0) (Language.DefinableFunction.const K)
        (Language.DefinableFunction.const w)
    exact Language.DefinablePred.comp (P := (𝗣𝗔 : ArithmeticTheory).Provable)
      (Language.DefinableFunction₁.comp (F := encodeFormula) ht)
  case z => exact native_d1_zero K w hw h
  case step i ih => exact native_d1_inherited ih

end
end PropSnd.NumeralRule.PositiveHistory
