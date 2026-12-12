import PropSnd.NumeralRule.PositiveHistoryD2Arithmetic

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment LO.Entailment.FiniteContext
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.Definability
open WitnessVectorBase NamedEncode NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V:=V) (L:=ℒₒᵣ)
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V

private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev Tm (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :=
  Bootstrapping.Term V ℒₒᵣ

def openVectorAndGraph (r p q : Tm V) : F V 0 :=
  (⌜normalFormula vectorAndGraph⌝ : F V 3).subst ![r,p,q]

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
def openRankAndBody (i K : V) : F V 3 :=
  let P := oneMatrix 0 (Internal.template vectorNamedProvability i K)
  let J := (⌜normalFormula vectorAndGraph⌝ : F V 3).subst ![#'2,#'0,#'1]
  let S := (⌜normalFormula sentenceDef⌝ : F V 1)
  J ➝ S.subst ![#'0] ➝ S.subst ![#'1] ➝ P.subst ![#'0] ➝ P.subst ![#'1] ➝ P.subst ![#'2]

def openRankAnd (i K : V) : F V 0 := ∀' ∀' ∀' openRankAndBody i K

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
theorem openRankAndBody_instance (i K : V) (p q r : Tm V) :
    (openRankAndBody i K).subst ![p,q,r] =
    openVectorAndGraph r p q ➝ openSentGuard p ➝ openSentGuard q ➝
      d3RankPred i K p ➝ d3RankPred i K q ➝ d3RankPred i K r := by
  simp [openRankAndBody,openVectorAndGraph,openSentGuard,d3RankPred,
    Bootstrapping.Semiformula.substs_substs]

open private oneMatrix oneMatrix_closed from PropSnd.NumeralRule.WitnessTupleActualPrepend in
open private quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof in
theorem openRankAndBody_shift (i K : V) :
    (openRankAndBody i K).shift = openRankAndBody i K := by
  simp [openRankAndBody,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed,
    oneMatrix_closed (Internal.only_template vectorNamedProvability K i)]

open private vectorZero_open from PropSnd.NumeralRule.PositiveHistoryOpenConsequenceZero in
private theorem rankPredZero (K : V) (t : Tm V) :
    d3RankPred 0 K t =
      (⌜normalFormula (stage vectorNamedProvability 0)⌝ : F V 2).subst ![SNum K,t] := by
  rw [d3RankPred,vectorZero_open]
  simp [Bootstrapping.Semiformula.substs_substs]

open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport in
theorem native_openRankAnd_zero (K : V) : 𝓣open ⊢ openRankAnd 0 K := by
  classical
  let p : Tm V := &'0
  let q : Tm V := &'1
  let r : Tm V := &'2
  let B : F V 4 := ⌜rankZeroAndBody⌝
  have h : 𝓣open ⊢ ∀' ∀' ∀' ∀' B := by
    have H : 𝓣open ⊢ (⌜∀' ∀' ∀' ∀' rankZeroAndBody⌝ : F V 0) :=
      (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)).mpr
        ⟨⌜paRankZeroVectorAnd.get⌝,proof_of_quote_proof _⟩
    simpa [B] using H
  have hs := TProof.specialize₄! h r q p (SNum K)
  have H : 𝓣open ⊢ openVectorAndGraph r p q ➝
      d3RankPred 0 K p ➝ d3RankPred 0 K q ➝ d3RankPred 0 K r := by
    simpa [B,rankZeroAndBody,quoteSubst,openVectorAndGraph,rankPredZero,
      Bootstrapping.Semiformula.substs_substs,FirstOrder.Semiterm.empty_typed_quote_bvar,
      Matrix.comp_vecCons',Matrix.vecHead,Matrix.vecTail,Fin.succ] using hs
  have H' : 𝓣open ⊢ (openRankAndBody 0 K).subst ![p,q,r] := by
    rw [openRankAndBody_instance]
    let Γ := [d3RankPred 0 K q,d3RankPred 0 K p,openSentGuard q,openSentGuard p,
      openVectorAndGraph r p q]
    have H0 : Γ ⊢[𝓣open] d3RankPred 0 K r :=
      (of'! H) ⨀ (FiniteContext.by_axm! (by simp [Γ])) ⨀
        (FiniteContext.by_axm! (by simp [Γ])) ⨀ (FiniteContext.by_axm! (by simp [Γ]))
    exact deduct'! (deduct! (deduct! (deduct! (deduct! H0))))
  exact native_close_three (openRankAndBody 0 K) (openRankAndBody_shift 0 K) H'

end
end PropSnd.NumeralRule.PositiveHistory
