import PropSnd.NumeralRule.PositiveHistoryD3NativeQuote

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase
open NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance d3InheritedQuoteDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev Tm (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)

def d3InheritedNativeBody (i K : V) (p q : Tm V) : F V 2 :=
  let rP := p.bShift.bShift
  let rQ := q.bShift.bShift
  let rI := (SNum i).bShift.bShift
  let rK := (SNum K).bShift.bShift
  (⌜normalFormula d3AtGraph⌝ : F V 4).subst ![#'1,rI,rK,rP] ⋏
  (⌜normalFormula vectorImpGraph⌝ : F V 3).subst ![#'0,#'1,rQ] ⋏
  (⌜normalFormula sentenceDef⌝ : F V 1).subst ![rQ] ⋏
  (⌜normalFormula vectorNamedProvability⌝ : F V 2).subst ![rK,#'0]

def d3InheritedNativeOutput (i K : V) (p q : Tm V) : F V 0 :=
  ∃' ∃' d3InheritedNativeBody i K p q

private def inheritedBody : Semisentence ℒₒᵣ 4 :=
  “q p K i. !(normalFormula d3AtSuccGraph) q i K p → ∃ u c,
    !(normalFormula d3AtGraph) u i K p ∧ !(normalFormula vectorImpGraph) c u q ∧
    !(normalFormula sentenceDef) q ∧ !(normalFormula vectorNamedProvability) K c”

set_option maxHeartbeats 1200000 in
private theorem pa_inheritedBody : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' inheritedBody := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] (∀' ∀' ∀' ∀' inheritedBody)
  simp [inheritedBody,normalFormula_eval]
  intro i K p q hQ
  have eQ : (fun j => FirstOrder.Semiterm.val (standardModel M) ![q,p,K,i] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 4),#3,#2,#1] j)) = ![q,i,K,p] := by
    funext j; fin_cases j <;> rfl
  rw [eQ,d3AtSuccGraph_read] at hQ
  change q = _ at hQ
  let u := Internal.atCode vectorNamedProvability i K p
  let c := Code.imp u q
  have eU : (fun j => FirstOrder.Semiterm.val (standardModel M) ![c,u,q,p,K,i] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 6),#5,#4,#3] j)) = ![u,i,K,p] := by
    funext j; fin_cases j <;> rfl
  have eC : (fun j => FirstOrder.Semiterm.val (standardModel M) ![c,u,q,p,K,i] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 6),#1,#2] j)) = ![c,u,q] := by
    funext j; fin_cases j <;> rfl
  have eB : (fun j => FirstOrder.Semiterm.val (standardModel M) ![c,u,q,p,K,i] Empty.elim
      (![ (#4 : ClosedSemiterm ℒₒᵣ 6),#0] j)) = ![K,c] := by
    funext j; fin_cases j <;> rfl
  refine ⟨u,c,?_,?_,?_,?_⟩
  · rw [eU,d3AtGraph_read]; rfl
  · rw [eC,vectorImpGraph_read]; rfl
  · rw [hQ]; exact Internal.sent_atCode _ _ _ _
  · rw [eB]
    have hh : VBase K c := by
      change VBase K (imp u q)
      rw [hQ]
      exact vector_positive_inherited_terminal i K p
    exact (vectorNamedProvability_exact ![K,c]).mpr ((vector_base_iff K c).mp hh)

open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport in
set_option maxHeartbeats 1500000 in
theorem native_d3InheritedQuote (i K : V) (p q : Tm V) :
    𝓣open ⊢ d3AtSuccNative i K p q ➝ d3InheritedNativeOutput i K p q := by
  have hQ : 𝓣open ⊢ (⌜∀' ∀' ∀' ∀' inheritedBody⌝ : F V 0) :=
    (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)).mpr
      ⟨⌜pa_inheritedBody.get⌝,proof_of_quote_proof _⟩
  have hB : 𝓣open ⊢ ∀' ∀' ∀' ∀' (⌜inheritedBody⌝ : F V 4) := by simpa using hQ
  have ht := TProof.specialize₄! hB q p (SNum K) (SNum i)
  let W : Bootstrapping.SemitermVec V ℒₒᵣ 4 0 := ![q,p,SNum K,SNum i]
  have eO : ((Bootstrapping.Semiterm.subst W)⨟ fun j => (⌜(![(#0 : ClosedSemiterm ℒₒᵣ 4),#3,#2,#1] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![q,SNum i,SNum K,p] := by
    funext j; fin_cases j <;> simp [W]
  have eU : ((Bootstrapping.Semiterm.subst W.q.q)⨟ fun j => (⌜(![(#1 : ClosedSemiterm ℒₒᵣ 6),#5,#4,#3] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 6)) =
      ![#'1,(SNum i).bShift.bShift,(SNum K).bShift.bShift,p.bShift.bShift] := by
    funext j; fin_cases j <;> simp [W,Bootstrapping.SemitermVec.q]
  have eC : ((Bootstrapping.Semiterm.subst W.q.q)⨟ fun j => (⌜(![(#0 : ClosedSemiterm ℒₒᵣ 6),#1,#2] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 6)) = ![#'0,#'1,q.bShift.bShift] := by
    funext j; fin_cases j <;> simp [W,Bootstrapping.SemitermVec.q]
  have eS : ((Bootstrapping.Semiterm.subst W.q.q)⨟ fun j => (⌜(![(#2 : ClosedSemiterm ℒₒᵣ 6)] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 6)) = ![q.bShift.bShift] := by
    funext j; fin_cases j; simp [W,Bootstrapping.SemitermVec.q]
  have eB : ((Bootstrapping.Semiterm.subst W.q.q)⨟ fun j => (⌜(![(#4 : ClosedSemiterm ℒₒᵣ 6),#0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 6)) = ![(SNum K).bShift.bShift,#'0] := by
    funext j; fin_cases j <;> simp [W,Bootstrapping.SemitermVec.q]
  change 𝓣open ⊢ (⌜inheritedBody⌝ : F V 4).subst W at ht
  simpa only [inheritedBody,d3AtSuccNative,d3InheritedNativeOutput,d3InheritedNativeBody,
    LCWQIsoGödelQuote.imply,LCWQIsoGödelQuote.ex,LCWQIsoGödelQuote.and,quoteSubst,
    Bootstrapping.Semiformula.substs_ex,Bootstrapping.Semiformula.substs_and,
    Bootstrapping.Semiformula.substs_imp,Bootstrapping.Semiformula.substs_substs,eO,eU,eC,eS,eB] using ht

end
end PropSnd.NumeralRule.PositiveHistory
