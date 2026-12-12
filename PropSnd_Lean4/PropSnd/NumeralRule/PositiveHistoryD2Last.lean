import PropSnd.NumeralRule.PositiveHistoryD2LookupLogic
import PropSnd.NumeralRule.PositiveHistoryD3FreshNative

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment LO.Entailment.FiniteContext
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.Definability
open WitnessVectorBase NamedEncode NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
set_option maxHeartbeats 1800000
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V:=V) (L:=ℒₒᵣ)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (d : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ d
private abbrev Tm (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ

private def constantTerminalBody : Semisentence ℒₒᵣ 2 :=
  “p K. !(normalFormula sentenceDef) p → !(normalFormula (Internal.terminal vectorNamedProvability)) K p p”

private theorem pa_constTermQuoted : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' constantTerminalBody := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ h
  change Semiformula.Evalbm M ![] (∀' ∀' constantTerminalBody)
  have hv : Semiformula.Evalbm M ![] vectorConstantTerminal := models_of_provable h paVectorConstantTerminal
  simpa [constantTerminalBody,vectorConstantTerminal,normalFormula_eval] using hv

open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport in
theorem native_constantTerminal (K p : Tm V) :
    𝓣open ⊢ openSentGuard p ➝ openTerminalAt K p p := by
  let B : F V 2 := ⌜constantTerminalBody⌝
  have H : 𝓣open ⊢ ∀' ∀' B := by
    have h : 𝓣open ⊢ (⌜∀' ∀' constantTerminalBody⌝ : F V 0) :=
      (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)).mpr
        ⟨⌜pa_constTermQuoted.get⌝,proof_of_quote_proof _⟩
    simpa [B] using h
  simpa [B,constantTerminalBody,openSentGuard,openTerminalAt,quoteSubst,
    Bootstrapping.Semiformula.substs_substs,FirstOrder.Semiterm.empty_typed_quote_bvar,
    Matrix.comp_vecCons',Matrix.vecHead,Matrix.vecTail,Fin.succ]
    using TProof.specialize₂! H p K

private def constantRangeBody : Semisentence ℒₒᵣ 2 :=
  “u p. !(normalFormula sentenceDef) p → !(normalFormula Internal.inRange) p u → p = u”

private theorem pa_constRangeQuoted : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' constantRangeBody := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ h
  change Semiformula.Evalbm M ![] (∀' ∀' constantRangeBody)
  have hv : Semiformula.Evalbm M ![] vectorConstantRange := models_of_provable h paVectorConstantRange
  simpa [constantRangeBody,vectorConstantRange,normalFormula_eval,eq_comm] using hv

open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport in
theorem native_constantRange (p u : Tm V) :
    𝓣open ⊢ openSentGuard p ➝ d3RangeNative p u ➝ (p ≐ u) := by
  let B : F V 2 := ⌜constantRangeBody⌝
  have H : 𝓣open ⊢ ∀' ∀' B := by
    have h : 𝓣open ⊢ (⌜∀' ∀' constantRangeBody⌝ : F V 0) :=
      (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)).mpr
        ⟨⌜pa_constRangeQuoted.get⌝,proof_of_quote_proof _⟩
    simpa [B] using h
  simpa [B,constantRangeBody,openSentGuard,d3RangeNative,quoteSubst,
    Bootstrapping.Semiformula.substs_substs,FirstOrder.Semiterm.empty_typed_quote_bvar,
    Matrix.comp_vecCons',Matrix.vecHead,Matrix.vecTail,Fin.succ]
    using TProof.specialize₂! H u p

open private openSentGuard_shift from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof in
open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
theorem native_last_constant_range {Γ : List (F V 0)} (i K : V) (p : Tm V)
    (hS : Γ ⊢[𝓣open] openSentGuard p) (h : Γ ⊢[𝓣open] d3RankPred i K p) :
    Γ ⊢[𝓣open] ∀' d3RangeQueryBody i K p := by
  classical
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply TProof.generalize!
  rw [d3RangeQueryBody_free]
  apply deduct!
  let u : Tm V := &'0
  let Δ := d3RangeNative p.shift u :: lookupShift Γ
  have liftHyp {A : F V 0} (h : Γ ⊢[𝓣open] A) : Δ ⊢[𝓣open] A.shift :=
    FiniteContext.weakening! (fun _ hx => List.mem_cons_of_mem _ hx) (native_ctx_shift_lookup h)
  have he : Δ ⊢[𝓣open] p.shift ≐ u :=
    (of'! (native_constantRange p.shift u)) ⨀ (by simpa only [openSentGuard_shift] using liftHyp hS) ⨀
      (FiniteContext.by_axm! (by simp [Δ]))
  have HP : Δ ⊢[𝓣open] d3RankPred i K p.shift := by
    simpa only [d3RankPred_shift] using liftHyp h
  exact (of'! (Bootstrapping.Arithmetic.replace (𝗣𝗔 : ArithmeticTheory)
    (oneMatrix 0 (Internal.template vectorNamedProvability i K)) p.shift u)) ⨀ he ⨀ HP

open private openTerminalMatrix openQuery from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof in
open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
theorem freshBody_instance (i K : V) (p m : Tm V) :
    (d3FreshBody i K p).subst ![m] = openTerminalAt (SNum K) p m ⋏ (∀' d3RangeQueryBody i K m) := by
  simp [d3FreshBody,openTerminalMatrix,openTerminalAt,openQuery,d3RangeQueryBody,
    Bootstrapping.Semiformula.substs_substs,Bootstrapping.SemitermVec.q]

open private ctxExIntro from PropSnd.NumeralRule.WitnessTupleTypedPrepend in
theorem native_last_constant {Γ : List (F V 0)} (i K : V) (p : Tm V)
    (hS : Γ ⊢[𝓣open] openSentGuard p) (h : Γ ⊢[𝓣open] d3RankPred i K p) :
    Γ ⊢[𝓣open] d3FreshBranch i K p := by
  classical
  apply ctxExIntro (d3FreshBody i K p) p
  rw [freshBody_instance]
  exact K!_intro ((of'! (native_constantTerminal (SNum K) p)) ⨀ hS)
    (native_last_constant_range i K p hS h)

end
end PropSnd.NumeralRule.PositiveHistory
