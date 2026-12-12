import PropSnd.NumeralRule.PositiveHistoryD3OpenBase
import PropSnd.NumeralRule.PositiveHistoryVectorTerminalSeed

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness PropSnd.Definability
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance d3LitInstDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n

private def d3AtSigma : 𝚺₁.Semisentence 4 :=
  .mkSigma “z i K p. ∃ u t, !pairDef u K p ∧ !pairDef t i u ∧
    !(Internal.atProgram vectorNamedProvability).graph z t”

private theorem d3AtSigma_exact : d3AtSigma.val = d3AtGraph := rfl

private theorem pa_d3AtNormalize :
    (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' (d3AtGraph ⭤ normalFormula d3AtGraph) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] (∀' ∀' ∀' ∀' (d3AtGraph ⭤ normalFormula d3AtGraph))
  simp [normalFormula_eval]

open private sigma_successor_native from PropSnd.NumeralRule.PositiveHistoryVectorTerminalSeed in
theorem native_d3At_instance (i K p : V) :
    let q := Internal.atCode vectorNamedProvability i K p
    𝓣open ⊢ (⌜normalFormula d3AtGraph⌝ : F V 4).subst ![SNum q,SNum i,SNum K,SNum p] := by
  let q := Internal.atCode vectorNamedProvability i K p
  let a : Fin 4 → V := ![q,i,K,p]
  have hSig : Hierarchy 𝚺 1 d3AtGraph := by
    rw [←d3AtSigma_exact]
    cases d3AtSigma with | mkSigma _ h => exact h
  have hv : Semiformula.Evalbm V a d3AtGraph := (d3AtGraph_read a).mpr rfl
  have hRaw := sigma_successor_native d3AtGraph hSig a hv
  have hEq : 𝓣open ⊢ (⌜∀' ∀' ∀' ∀' (d3AtGraph ⭤ normalFormula d3AtGraph)⌝ : F V 0) :=
    (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)).mpr
      ⟨⌜pa_d3AtNormalize.get⌝,proof_of_quote_proof _⟩
  have hE : 𝓣open ⊢ ∀' ∀' ∀' ∀' ((⌜d3AtGraph⌝ : F V 4) ⭤ ⌜normalFormula d3AtGraph⌝) := by
    simpa using hEq
  have hOpen := TProof.specialize₄! hE (SNum q) (SNum i) (SNum K) (SNum p)
  have hIff : 𝓣open ⊢ ((⌜d3AtGraph⌝ : F V 4).subst ![SNum q,SNum i,SNum K,SNum p]) ⭤
      ((⌜normalFormula d3AtGraph⌝ : F V 4).subst ![SNum q,SNum i,SNum K,SNum p]) := by
    simpa using hOpen
  have ev : (fun j => SNum (a j)) = ![SNum q,SNum i,SNum K,SNum p] := by
    funext j; fin_cases j <;> rfl
  rw [ev] at hRaw
  exact (iff_of_E! hIff).mp hRaw

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
theorem native_d3Open_literal (i K p : V)
    (h : 𝓣open ⊢ d3Open i K) :
    let q := Internal.atCode vectorNamedProvability i K p
    (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula
      (imp q (Internal.atCode vectorNamedProvability i K q))) := by
  let P := Internal.template vectorNamedProvability i K
  let q := Internal.atCode vectorNamedProvability i K p
  let A := oneMatrix 0 P
  have ht : 𝓣open ⊢ (d3OpenBody i K).subst ![SNum q,SNum p] :=
    TProof.specialize₂! (φ:=d3OpenBody i K) h (SNum q) (SNum p)
  have eig (w t : V) : (SNum w).bShift.bShift.subst ![SNum q,SNum t] = SNum w := by
    let vs : Bootstrapping.SemitermVec V ℒₒᵣ 2 0 := ![SNum q,SNum t]
    apply Bootstrapping.Semiterm.ext
    change termSubst ℒₒᵣ vs.val (termBShift ℒₒᵣ (termBShift ℒₒᵣ (successorNumeral w))) =
      successorNumeral w
    simp only [successorNumeral_termBShift,successorNumeral_termSubst w vs.isSemitermVec]
  have hb : 𝓣open ⊢ ((⌜normalFormula d3AtGraph⌝ : F V 4).subst ![SNum q,SNum i,SNum K,SNum p]) ➝
      A.subst ![SNum p] ➝ A.subst ![SNum q] := by
    simpa [d3OpenBody,A,P,Bootstrapping.Semiformula.substs_substs,eig] using ht
  have hl := (tprovable_iff_provable (V:=V) (L:=ℒₒᵣ) (T:=𝗣𝗔)).mp (hb ⨀ native_d3At_instance i K p)
  change (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula (imp (replace 0 (num p) P) (replace 0 (num q) P)))
  rw [encode_imp,(encode_signed _).2.2,←instantiate_encodeFormula,←instantiate_encodeFormula]
  exact hl

end
end PropSnd.NumeralRule.PositiveHistory
