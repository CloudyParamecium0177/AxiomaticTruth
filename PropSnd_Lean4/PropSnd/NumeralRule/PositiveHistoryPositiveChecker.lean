import PropSnd.NumeralRule.WitnessVectorDeduction
import PropSnd.NumeralRule.NativeLobBaseIntrospection
import PropSnd.NumeralRule.NativeLobFixedInstances

/-! Positive fixed checker instances, at literal old codes. Neither
source-to-PA reflection nor necessitation of a source-only result is used. -/
namespace PropSnd.NumeralRule.PositiveHistory
open LO.Entailment
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open NativeGuardRecognition NativeFixedNormalize NativeLobFixedInstances
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance positiveCheckerDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne

open private namedProvSigma namedProvSigma_literal from PropSnd.NumeralRule.NativeLobBaseIntrospection in
private def vectorProvSigma : 𝚺₁.Semisentence 2 :=
  .mkSigma “K w. ∃ J, !vectorToSeqP.graph J K ∧ !namedProvSigma J w”

open private namedProvSigma_literal from PropSnd.NumeralRule.NativeLobBaseIntrospection in
private theorem vectorProvSigma_literal : vectorProvSigma.val = vectorNamedProvability := by
  simp only [vectorProvSigma,namedProvSigma_literal,vectorNamedProvability]
  rfl

private def vectorStageZeroSigma : 𝚺₁.Semisentence 2 :=
  .mkSigma “K w. !sentenceSigma w ∧ !vectorProvSigma K w”

private theorem vectorStageZeroSigma_read (v : Fin 2 → V) :
    Semiformula.Evalbm V v vectorStageZeroSigma.val ↔
      Semiformula.Evalbm V v (stage vectorNamedProvability 0) := by
  simp [vectorStageZeroSigma,sentenceSigma_exact,vectorProvSigma_literal,stage]

private def terminalGraphSigma : 𝚺₁.Semisentence 3 :=
  .mkSigma “z m w. ∃ t, !pairDef t m w ∧ !(Program.imp (.allQ .zero (.fst .arg)) (.snd .arg)).graph z t”

private theorem terminalGraphSigma_literal : terminalGraphSigma.val = terminalGraph := rfl

private def vectorTerminalSigma : 𝚺₁.Semisentence 3 :=
  .mkSigma “K w m. !sentenceSigma w ∧ !matrixSigma m ∧
    ∃ v, !terminalGraphSigma v m w ∧ !vectorProvSigma K v”

open private eval_terminal from PropSnd.NumeralRule.Interpretation in
private theorem vectorTerminalSigma_read (k w m : V) :
    Semiformula.Evalbm V ![k,w,m] vectorTerminalSigma.val ↔
      Semiformula.Evalbm V ![k,w,m] (Internal.terminal vectorNamedProvability) := by
  rw [eval_terminal]
  have e : (fun i => FirstOrder.Semiterm.val (standardModel V)
      ![Code.imp (allQ 0 m) w,k,w,m] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 4), #0] i)) = ![k,Code.imp (allQ 0 m) w] := by
    funext i
    fin_cases i <;> rfl
  simp [vectorTerminalSigma,sentenceSigma_exact,matrixSigma_exact,terminalGraphSigma_literal,
    vectorProvSigma_literal,e]

private theorem stageZeroEquiv : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀'
    (normalFormula vectorStageZeroSigma.val ⭤ normalFormula (stage vectorNamedProvability 0)) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,normalFormula_eval,vectorStageZeroSigma_read]

private theorem terminalEquiv : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀'
    (normalFormula vectorTerminalSigma.val ⭤ normalFormula (Internal.terminal vectorNamedProvability)) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] (∀' ∀' ∀'
    (normalFormula vectorTerminalSigma.val ⭤ normalFormula (Internal.terminal vectorNamedProvability)))
  simp [normalFormula_eval,vectorTerminalSigma_read]

open private trueSigmaPair from PropSnd.NumeralRule.NativeInRangeCertificate in
open private qfVal from PropSnd.NumeralRule.NativeLobBaseIntrospection in
theorem vector_stageZero_positive_native (K w : V)
    (h : Semiformula.Evalbm V ![K,w] (stage vectorNamedProvability 0)) :
    (𝗣𝗔 : ArithmeticTheory).Provable
      (encodeFormula (qf 3 ![num K,num w] (stage vectorNamedProvability 0))) := by
  let L := normalFormula vectorStageZeroSigma.val
  let R := normalFormula (stage vectorNamedProvability 0)
  have hS : Hierarchy 𝚺 1 vectorStageZeroSigma.val := by
    cases vectorStageZeroSigma with | mkSigma _ h => exact h
  have hC := trueSigmaPair hS K w ((vectorStageZeroSigma_read ![K,w]).mpr h)
  rw [qfVal] at hC ⊢
  have he : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      (⌜∀' ∀' (L ⭤ R)⌝ : Bootstrapping.Formula V ℒₒᵣ) :=
    (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)).mpr
      ⟨⌜stageZeroEquiv.get⌝,proof_of_quote_proof _⟩
  have he' : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      ∀' ∀' ((⌜L⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2) ⭤ ⌜R⌝) := by simpa using he
  have he'' := TProof.specialize₂! he' (SNum K) (SNum w)
  have hf : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      (⌜L⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![SNum K,SNum w] :=
    (tprovable_iff_provable (V:=V) (L:=ℒₒᵣ) (T:=𝗣𝗔)).mpr hC
  have hi : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      ((⌜L⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![SNum K,SNum w]) ⭤
      ((⌜R⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![SNum K,SNum w]) := by
    simpa using he''
  exact (tprovable_iff_provable (V:=V) (L:=ℒₒᵣ) (T:=𝗣𝗔)).mp ((iff_of_E! hi).mp hf)

theorem vector_terminal_positive_native (K w m : V)
    (h : Semiformula.Evalbm V ![K,w,m] (Internal.terminal vectorNamedProvability)) :
    (𝗣𝗔 : ArithmeticTheory).Provable
      (encodeFormula (qf 3 ![num K,num w,num m] (Internal.terminal vectorNamedProvability))) := by
  let L := normalFormula vectorTerminalSigma.val
  let R := normalFormula (Internal.terminal vectorNamedProvability)
  have hS : Hierarchy 𝚺 1 vectorTerminalSigma.val := by
    cases vectorTerminalSigma with | mkSigma _ h => exact h
  have hC := sigmaIII hS K w m ((vectorTerminalSigma_read K w m).mpr h)
  have he : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      (⌜∀' ∀' ∀' (L ⭤ R)⌝ : Bootstrapping.Formula V ℒₒᵣ) :=
    (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)).mpr
      ⟨⌜terminalEquiv.get⌝,proof_of_quote_proof _⟩
  have he' : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      ∀' ∀' ∀' ((⌜L⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3) ⭤ ⌜R⌝) := by simpa using he
  have e := encode_qf_successor 3 ![K,w,m] (Internal.terminal vectorNamedProvability)
  have ev : (fun i => num (![K,w,m] i)) = ![num K,num w,num m] := by
    funext i
    fin_cases i <;> rfl
  rw [ev] at e
  have uv : (fun i => SNum (![K,w,m] i)) = ![SNum K,SNum w,SNum m] := by
    funext i
    fin_cases i <;> rfl
  rw [show encodeFormula (qf 3 ![num K,num w,num m] (Internal.terminal vectorNamedProvability)) =
    ((⌜R⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst ![SNum K,SNum w,SNum m]).val by
      simpa only [R,SNum,←uv] using e]
  have ht : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      ((⌜L⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst ![SNum K,SNum w,SNum m]) ⭤
      ((⌜R⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst ![SNum K,SNum w,SNum m]) := by
    simpa using TProof.specialize₃! he' (SNum K) (SNum w) (SNum m)
  exact (tprovable_iff_provable (V:=V) (L:=ℒₒᵣ) (T:=𝗣𝗔)).mp ((iff_of_E! ht).mp hC)

open private replace_qf_zero map₂ from PropSnd.NumeralRule.Interpretation in
theorem truth_vector_rank_zero_positive {T : V → Prop} (cl : Clauses T) (K w : V) :
    T (Internal.atCode vectorNamedProvability 0 K w) →
    T (Internal.atCode vectorNamedProvability 0 K
      (Internal.atCode vectorNamedProvability 0 K w)) := by
  intro H
  let b := vectorNamedProvability
  let q := Internal.atCode b 0 K w
  have H' : Level VBase 0 K w :=
    (Internal.truth_atCode_standard cl b 0 K w).mp H
  have HP : Semiformula.Evalbm V ![K,w] (stage b 0) :=
    (eval_stage b 0 K w).mpr H'
  have hq : q = qf 3 ![num K,num w] (stage b 0) := by
    unfold q Internal.atCode
    rw [Internal.template_zero,replace_qf_zero,map₂,sub_num,sub_variableTerm,if_pos rfl]
  have hh := vector_stageZero_positive_native K w HP
  rw [←hq] at hh
  obtain ⟨d,hd⟩ := hh
  apply (Internal.truth_atCode_standard cl b 0 K q).mpr
  exact ⟨Internal.sent_atCode b 0 K w,
    (vector_base_iff K q).mpr ⟨d,FinitePAProof.native_PA_proof_in_extension hd⟩⟩

end
end PropSnd.NumeralRule.PositiveHistory
