import PropSnd.NumeralRule.PositiveHistoryD3NativeTemplates

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase
open NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance d3NativeQuoteDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev Tm (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)

private theorem native_quote₅ (B : Semisentence ℒₒᵣ 5)
    (h : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' ∀' B) (a b c d e : Tm V) :
    𝓣open ⊢ (⌜B⌝ : F V 5).subst ![a,b,c,d,e] := by
  let N : F V 5 := ⌜B⌝
  have hQ : 𝓣open ⊢ (⌜∀' ∀' ∀' ∀' ∀' B⌝ : F V 0) :=
    (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)).mpr
      ⟨⌜h.get⌝,proof_of_quote_proof _⟩
  have hQ' : 𝓣open ⊢ ∀' ∀' ∀' ∀' ∀' N := by simpa [N] using hQ
  have hx := TProof.specialize₄! hQ' b c d e
  have hy : 𝓣open ⊢ ∀' (N.subst ![#'0,b.bShift,c.bShift,d.bShift,e.bShift]) := by
    simpa [Bootstrapping.SemitermVec.q] using hx
  have hz := TProof.specialize! hy a
  simpa [N,Bootstrapping.Semiformula.substs_substs] using hz

private def nativeLookupBody : Semisentence ℒₒᵣ 5 :=
  “v n m K i. !(normalFormula d3WitnessGraph) n i K m → !(normalFormula Internal.inRange) n v →
    ∃ u q c, !(normalFormula Internal.inRange) m u ∧ !(normalFormula d3AtGraph) q i K u ∧
      !(normalFormula vectorImpGraph) c q v ∧ !(normalFormula sentenceDef) v ∧
      !(normalFormula vectorNamedProvability) K c”

private theorem pa_nativeLookupBody :
    (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' ∀' nativeLookupBody := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ h
  change Semiformula.Evalbm M ![] (∀' ∀' ∀' ∀' ∀' nativeLookupBody)
  have hv : Semiformula.Evalbm M ![] d3InputLookup := models_of_provable h pa_d3InputLookup
  simpa [nativeLookupBody,d3InputLookup,normalFormula_eval] using hv

private def nativeWitnessTotalBody : Semisentence ℒₒᵣ 5 :=
  “m q p K i. !(normalFormula d3AtSuccGraph) q i K p →
    !(normalFormula (Internal.terminal vectorNamedProvability)) K p m →
    ∃ n, !(normalFormula d3WitnessGraph) n i K m ∧
      !(normalFormula (Internal.terminal vectorNamedProvability)) K q n”

private theorem pa_nativeWitnessTotalBody :
    (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' ∀' nativeWitnessTotalBody := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ h
  change Semiformula.Evalbm M ![] (∀' ∀' ∀' ∀' ∀' nativeWitnessTotalBody)
  have hv : Semiformula.Evalbm M ![] d3WitnessTotal := models_of_provable h pa_d3WitnessTotal
  simpa [nativeWitnessTotalBody,d3WitnessTotal,normalFormula_eval] using hv

open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport in
set_option maxHeartbeats 1200000 in
theorem native_d3Lookup (i K : V) (m n v : Tm V) :
    𝓣open ⊢ d3WitnessNative i K m n ➝ d3RangeNative n v ➝ d3LookupOutput i K m v := by
  have ht := native_quote₅ nativeLookupBody pa_nativeLookupBody v n m (SNum K) (SNum i)
  let W : Bootstrapping.SemitermVec V ℒₒᵣ 5 0 := ![v,n,m,SNum K,SNum i]
  have eN : ((Bootstrapping.Semiterm.subst W)⨟ fun j => (⌜(![(#1 : ClosedSemiterm ℒₒᵣ 5), #4, #3, #2] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 5)) = ![n,SNum i,SNum K,m] := by
    funext j; fin_cases j <;> simp [W]
  have eR : ((Bootstrapping.Semiterm.subst W)⨟ fun j => (⌜(![(#1 : ClosedSemiterm ℒₒᵣ 5), #0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 5)) = ![n,v] := by
    funext j; fin_cases j <;> simp [W]
  have eU : ((Bootstrapping.Semiterm.subst W.q.q.q)⨟ fun j => (⌜(![(#5 : ClosedSemiterm ℒₒᵣ 8), #2] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 8)) = ![m.bShift.bShift.bShift,#'2] := by
    funext j; fin_cases j <;> simp [W,Bootstrapping.SemitermVec.q]
  have eQ : ((Bootstrapping.Semiterm.subst W.q.q.q)⨟ fun j => (⌜(![(#1 : ClosedSemiterm ℒₒᵣ 8), #7, #6, #2] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 8)) = ![#'1,(SNum i).bShift.bShift.bShift,(SNum K).bShift.bShift.bShift,#'2] := by
    funext j; fin_cases j <;> simp [W,Bootstrapping.SemitermVec.q]
  have eI : ((Bootstrapping.Semiterm.subst W.q.q.q)⨟ fun j => (⌜(![(#0 : ClosedSemiterm ℒₒᵣ 8), #1, #3] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 8)) = ![#'0,#'1,v.bShift.bShift.bShift] := by
    funext j; fin_cases j <;> simp [W,Bootstrapping.SemitermVec.q]
  have eS : ((Bootstrapping.Semiterm.subst W.q.q.q)⨟ fun j => (⌜(![(#3 : ClosedSemiterm ℒₒᵣ 8)] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 8)) = ![v.bShift.bShift.bShift] := by
    funext j; fin_cases j; simp [W,Bootstrapping.SemitermVec.q]
  have eB : ((Bootstrapping.Semiterm.subst W.q.q.q)⨟ fun j => (⌜(![(#6 : ClosedSemiterm ℒₒᵣ 8), #0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 8)) = ![(SNum K).bShift.bShift.bShift,#'0] := by
    funext j; fin_cases j <;> simp [W,Bootstrapping.SemitermVec.q]
  change 𝓣open ⊢ (⌜nativeLookupBody⌝ : F V 5).subst W at ht
  simpa only [nativeLookupBody,d3WitnessNative,d3RangeNative,d3LookupOutput,d3LookupBody,
    LCWQIsoGödelQuote.imply,LCWQIsoGödelQuote.ex,LCWQIsoGödelQuote.and,quoteSubst,
    Bootstrapping.Semiformula.substs_ex,Bootstrapping.Semiformula.substs_and,
    Bootstrapping.Semiformula.substs_imp,Bootstrapping.Semiformula.substs_substs,
    eN,eR,eU,eQ,eI,eS,eB] using ht

open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport in
set_option maxHeartbeats 1200000 in
theorem native_d3WitnessTotal (i K : V) (p q m : Tm V) :
    𝓣open ⊢ d3AtSuccNative i K p q ➝ openTerminalAt (SNum K) p m ➝ d3WitnessOutput i K m q := by
  have ht := native_quote₅ nativeWitnessTotalBody pa_nativeWitnessTotalBody m q p (SNum K) (SNum i)
  let W : Bootstrapping.SemitermVec V ℒₒᵣ 5 0 := ![m,q,p,SNum K,SNum i]
  have eQ : ((Bootstrapping.Semiterm.subst W)⨟ fun j => (⌜(![(#1 : ClosedSemiterm ℒₒᵣ 5), #4, #3, #2] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 5)) = ![q,SNum i,SNum K,p] := by
    funext j; fin_cases j <;> simp [W]
  have eT : ((Bootstrapping.Semiterm.subst W)⨟ fun j => (⌜(![(#3 : ClosedSemiterm ℒₒᵣ 5), #2, #0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 5)) = ![SNum K,p,m] := by
    funext j; fin_cases j <;> simp [W]
  have eW : ((Bootstrapping.Semiterm.subst W.q)⨟ fun j => (⌜(![(#0 : ClosedSemiterm ℒₒᵣ 6), #5, #4, #1] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 6)) = ![#'0,(SNum i).bShift,(SNum K).bShift,m.bShift] := by
    funext j; fin_cases j <;> simp [W,Bootstrapping.SemitermVec.q]
  have eO : ((Bootstrapping.Semiterm.subst W.q)⨟ fun j => (⌜(![(#4 : ClosedSemiterm ℒₒᵣ 6), #2, #0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 6)) = ![(SNum K).bShift,q.bShift,#'0] := by
    funext j; fin_cases j <;> simp [W,Bootstrapping.SemitermVec.q]
  change 𝓣open ⊢ (⌜nativeWitnessTotalBody⌝ : F V 5).subst W at ht
  simpa only [nativeWitnessTotalBody,d3AtSuccNative,openTerminalAt,d3WitnessOutput,d3WitnessBody,
    LCWQIsoGödelQuote.imply,LCWQIsoGödelQuote.ex,LCWQIsoGödelQuote.and,quoteSubst,
    Bootstrapping.Semiformula.substs_ex,Bootstrapping.Semiformula.substs_and,
    Bootstrapping.Semiformula.substs_imp,Bootstrapping.Semiformula.substs_substs,
    eQ,eT,eW,eO] using ht

end
end PropSnd.NumeralRule.PositiveHistory
