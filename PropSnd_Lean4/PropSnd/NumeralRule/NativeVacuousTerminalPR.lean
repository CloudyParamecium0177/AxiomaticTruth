import PropSnd.NumeralRule.NativeTermFourSpecialize
import PropSnd.NumeralRule.PositiveHistoryOpenTerminalQuote
import PropSnd.NumeralRule.WitnessVectorJointLogic
import PropSnd.NumeralRule.FinitePAProofEmpty

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness FinitePAProof
  NativeFixedNormalize PositiveHistory WitnessVectorBase NativeProofTermSpecialize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
set_option maxHeartbeats 1400000
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev FVac (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev TVac (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :=
  Bootstrapping.Term V ℒₒᵣ
private abbrev SNT := normalFormula PropSnd.Arithmetic.sentenceDef
private abbrev NT := normalFormula (Internal.terminal vectorNamedProvability)
private def vacBody : Semisentence ℒₒᵣ 2 := “p K. !SNT p → !NT K p p”
private def vacSentence : Sentence ℒₒᵣ := ∀' ∀' vacBody

open private eval_terminal from PropSnd.NumeralRule.Interpretation in
private theorem paVac : PA ⊢ vacSentence := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] vacSentence
  simp [vacSentence,vacBody,normalFormula_eval]
  intro K p hp
  have e : (fun j => FirstOrder.Semiterm.val (standardModel M) ![p,K] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 2),#0,#0] j)) = ![K,p,p] := by
    funext j; fin_cases j <;> rfl
  rw [e,eval_terminal]
  have hA : Sent (allQ 0 p) := sent_all (fun x t _ => hp x t)
  exact ⟨hp,hA,vector_base_vacuous_terminal hp K⟩

open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport in
private theorem vacBody_exact (K p : TVac V) :
    (⌜vacBody⌝ : FVac V 2).subst ![p,K] = openSentGuard p ➝ openTerminalAt K p p := by
  let w : Bootstrapping.SemitermVec V ℒₒᵣ 2 0 := ![p,K]
  have eP : ((Bootstrapping.Semiterm.subst w)⨟ fun j => (⌜(![(#0 : ClosedSemiterm ℒₒᵣ 2)] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 2)) = ![p] := by
    funext j; fin_cases j; simp [w]
  have eT : ((Bootstrapping.Semiterm.subst w)⨟ fun j => (⌜(![(#1 : ClosedSemiterm ℒₒᵣ 2),#0,#0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 2)) = ![K,p,p] := by
    funext j; fin_cases j <;> simp [w]
  change (⌜vacBody⌝ : FVac V 2).subst w = _
  simp only [vacBody,LCWQIsoGödelQuote.imply,quoteSubst,Bootstrapping.Semiformula.substs_imp,
    Bootstrapping.Semiformula.substs_substs,eP,eT,openSentGuard,openTerminalAt]

private def zF : ℕ := ⌜vacSentence⌝
private def zD : ℕ := ⌜paVac.get⌝
private theorem zProof :
    Proof (V:=V) 0 (↑zD : V) (↑zF : V) := by
  have eD : (↑zD : V) = (⌜paVac.get⌝ : V) := coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ) paVac.get
  have eF : (↑zF : V) = (⌜vacSentence⌝ : V) := FirstOrder.Sentence.coe_quote_eq_quote (V:=V) vacSentence
  rw [eD,eF,proof_empty]
  exact proof_of_quote_proof (V:=V) paVac.get

def vacuousTerminalStateP : Program :=
  let st := .pair (.constant zD) (.constant zF)
  let d := .call specializeTermState (.pair st (.snd .arg))
  .call specializeTermState (.pair d (.fst .arg))

open private typedState from PropSnd.NumeralRule.NativeTermFourSpecialize in
attribute [local irreducible] specializeTermState zD zF in
theorem vacuousTerminalStateP_checked (K p : TVac V) :
    let st := vacuousTerminalStateP.eval ⟪p.val,K.val⟫
    π₂ st = ((openSentGuard p ➝ openTerminalAt K p p) : FVac V 0).val ∧
      Proof 0 (π₁ st) (π₂ st) := by
  let B : FVac V 2 := ⌜vacBody⌝
  let B₁ : FVac V 1 := B.subst (Bootstrapping.SemitermVec.q (![K] : Bootstrapping.SemitermVec V ℒₒᵣ 1 0))
  have eF : (↑zF : V) = (∀' ∀' B : FVac V 0).val := by
    have e : (↑zF : V) = (⌜vacSentence⌝ : V) := by
      simpa only [zF] using (FirstOrder.Sentence.coe_quote_eq_quote (V:=V) vacSentence)
    exact e.trans (by simp only [B,vacSentence,FirstOrder.Sentence.quote_eq,LCWQIsoGödelQuote.all])
  let r := specializeTermState.eval ⟪⟪(↑zD : V),(↑zF : V)⟫,K.val⟫
  have e1 : (∀' B : FVac V 1).subst ![K] = ∀' B₁ := by simp [B₁]
  have h1 := typedState (∀' B) K (eF ▸ zProof (V:=V))
  rw [e1,←eF] at h1
  have h1' : Proof 0 (π₁ r) (∀' B₁ : FVac V 0).val := h1.1 ▸ h1.2
  have er : (⟪π₁ r,(∀' B₁ : FVac V 0).val⟫ : V) = r := by rw [←h1.1]; exact pair_unpair _
  have h2 := typedState B₁ p h1'
  rw [er] at h2
  have em : B₁.subst ![p] = B.subst ![p,K] := by
    simp [B₁,Bootstrapping.Semiformula.substs_substs,Bootstrapping.SemitermVec.q,
      Matrix.vecHead,Matrix.vecTail,Fin.succ]
  rw [em,vacBody_exact] at h2
  simpa [vacuousTerminalStateP,r] using h2

end
end PropSnd.NumeralRule.NativeJointTerminal

