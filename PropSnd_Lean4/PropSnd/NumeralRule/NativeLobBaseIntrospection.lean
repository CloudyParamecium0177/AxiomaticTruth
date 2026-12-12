import PropSnd.NumeralRule.NativeGuardRecognition
import PropSnd.NumeralRule.NativeInRangeCertificate
import PropSnd.NumeralRule.NativeNegativeBase

/-! The fixed arithmetical D3 readout at rank zero, for the actual old
formula code and the chosen finite-extension PA checker. -/
namespace PropSnd.NumeralRule.NativeLobBaseIntrospection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness NamedEncode
open NativeFixedNormalize NativeGuardRecognition
open scoped LO.FirstOrder.Arithmetic
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
noncomputable section
set_option maxHeartbeats 1000000

private def finiteProvSigma : 𝚺₁.Semisentence 2 :=
  .mkSigma “k w. ∃ d, ∃ s, !insertDef s w 0 ∧ !FinitePAProof.blueprint.fixpointDef d k ∧ !fstIdxDef s d”
private def namedProvSigma : 𝚺₁.Semisentence 2 :=
  .mkSigma “K w. ∃ j k q, !lhDef j K ∧ !premisePrefixGraph k K j ∧
    !encodeFormulaGraph q w ∧ !finiteProvSigma k q”

private theorem namedProvSigma_literal : namedProvSigma.val = namedProvability := rfl

def baseSigma : 𝚺₁.Semisentence 2 :=
  .mkSigma “K w. !sentenceSigma w ∧ !namedProvSigma K w”

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem baseSigma_exact (v : Fin 2 → V) :
    (V ⊧/v baseSigma.val) ↔ (V ⊧/v (stage namedProvability 0)) := by
  simp [baseSigma,namedProvSigma_literal,sentenceSigma_exact,stage]

private def eqBase : Semisentence ℒₒᵣ 2 :=
  normalFormula baseSigma.val ⭤ normalFormula (stage namedProvability 0)

theorem paBaseQuoteEquiv : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' eqBase := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,eqBase,normalFormula_eval,baseSigma_exact]

private theorem baseEquivNative (K w : V) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      (⌜normalFormula baseSigma.val⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![SNum K,SNum w]
      ⭤
      (⌜normalFormula (stage namedProvability 0)⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![SNum K,SNum w] := by
  have h : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      (⌜∀' ∀' eqBase⌝ : Bootstrapping.Semiformula V ℒₒᵣ 0) :=
    (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)).mpr
      ⟨⌜paBaseQuoteEquiv.get⌝,proof_of_quote_proof _⟩
  have h' : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      ∀' ∀' (⌜eqBase⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2) := by simpa using h
  simpa [eqBase] using TProof.specialize₂! h' (SNum K) (SNum w)

private theorem qfVal (φ : Semisentence ℒₒᵣ 2) (K w : V) :
    encodeFormula (qf 3 ![num K,num w] φ) =
      ((⌜normalFormula φ⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![SNum K,SNum w]).val := by
  have e := encode_qf_successor 3 ![K,w] φ
  have ev : (fun i => num (![K,w] i)) = ![num K,num w] := by
    funext i
    fin_cases i <;> rfl
  rw [ev] at e
  have uv : (fun i => SNum (![K,w] i)) = ![SNum K,SNum w] := by
    funext i
    fin_cases i <;> rfl
  simpa only [SNum,←uv] using e

open private trueSigmaPair from PropSnd.NumeralRule.NativeInRangeCertificate in
open private literal_zero from PropSnd.NumeralRule.NativeNegativeBase in
theorem rankZero_introspection_proof (K w : V)
    (h : V ⊧/![K,w] (stage namedProvability 0)) :
    (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula (Internal.atCode namedProvability 0 K w)) := by
  have hSigma : Hierarchy 𝚺 1 baseSigma.val := by
    cases baseSigma with | mkSigma _ h => exact h
  have hq := trueSigmaPair hSigma K w ((baseSigma_exact ![K,w]).mpr h)
  rw [qfVal] at hq
  rw [literal_zero,qfVal]
  apply (tprovable_iff_provable (L:=ℒₒᵣ) (V:=V) (T:=𝗣𝗔)).mp
  exact (iff_of_E! (baseEquivNative K w)).mp
    ((tprovable_iff_provable (L:=ℒₒᵣ) (V:=V) (T:=𝗣𝗔)).mpr hq)

theorem rankZero_introspection_named (K w : V)
    (h : V ⊧/![K,w] (stage namedProvability 0)) :
    (V ⊧/![K,Internal.atCode namedProvability 0 K w] (stage namedProvability 0)) := by
  have hq := rankZero_introspection_proof K w h
  obtain ⟨d,hd⟩ := hq
  simp [stage,namedProvability_exact,Internal.sent_atCode]
  exact ⟨d,FinitePAProof.native_PA_proof_in_extension hd⟩


end
end PropSnd.NumeralRule.NativeLobBaseIntrospection
