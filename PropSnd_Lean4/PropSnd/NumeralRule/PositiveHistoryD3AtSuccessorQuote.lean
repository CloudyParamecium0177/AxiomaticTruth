import PropSnd.NumeralRule.PositiveHistoryD3NativeTemplates

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness PropSnd.Definability
open NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance d3AtSuccQuoteDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev Tm (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ

private def atSuccBody : Semisentence ℒₒᵣ 4 :=
  “q p K i. !(normalFormula d3AtGraph) q (i+1) K p → !(normalFormula d3AtSuccGraph) q i K p”

private theorem pa_atSuccBody : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' atSuccBody := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] (∀' ∀' ∀' ∀' atSuccBody)
  simp [atSuccBody,normalFormula_eval]
  intro i K p q h
  have eI : (fun j => FirstOrder.Semiterm.val (standardModel M) ![q,p,K,i] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 4),‘(#3 + 1)’,#2,#1] j)) = ![q,i+1,K,p] := by
    funext j; fin_cases j <;> simp
  have eO : (fun j => FirstOrder.Semiterm.val (standardModel M) ![q,p,K,i] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 4),#3,#2,#1] j)) = ![q,i,K,p] := by
    funext j; fin_cases j <;> rfl
  rw [eI,d3AtGraph_read] at h
  rw [eO,d3AtSuccGraph_read]
  exact h

open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport in
theorem native_d3AtSucc (i K : V) (p q : Tm V) :
    𝓣open ⊢ d3AtNative (i+1) K p q ➝ d3AtSuccNative i K p q := by
  have hQ : 𝓣open ⊢ (⌜∀' ∀' ∀' ∀' atSuccBody⌝ : F V 0) :=
    (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)).mpr
      ⟨⌜pa_atSuccBody.get⌝,proof_of_quote_proof _⟩
  have hS : 𝓣open ⊢ ∀' ∀' ∀' ∀' (⌜atSuccBody⌝ : F V 4) := by simpa using hQ
  have ht := TProof.specialize₄! hS q p (SNum K) (SNum i)
  let W : Bootstrapping.SemitermVec V ℒₒᵣ 4 0 := ![q,p,SNum K,SNum i]
  have eI : ((Bootstrapping.Semiterm.subst W)⨟ fun j => (⌜(![(#0 : ClosedSemiterm ℒₒᵣ 4),‘(#3 + 1)’,#2,#1] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![q,SNum (i+1),SNum K,p] := by
    funext j
    fin_cases j <;> simp [W]
    apply Bootstrapping.Semiterm.ext
    simp [SNum,qqAdd]
  have eO : ((Bootstrapping.Semiterm.subst W)⨟ fun j => (⌜(![(#0 : ClosedSemiterm ℒₒᵣ 4),#3,#2,#1] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![q,SNum i,SNum K,p] := by
    funext j; fin_cases j <;> simp [W]
  change 𝓣open ⊢ (⌜atSuccBody⌝ : F V 4).subst W at ht
  simpa only [atSuccBody,d3AtNative,d3AtSuccNative,LCWQIsoGödelQuote.imply,quoteSubst,
    Bootstrapping.Semiformula.substs_imp,Bootstrapping.Semiformula.substs_substs,eI,eO] using ht

end
end PropSnd.NumeralRule.PositiveHistory
