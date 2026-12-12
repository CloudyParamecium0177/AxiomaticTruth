import PropSnd.NumeralRule.PositiveHistoryD3BaseArithmetic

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
noncomputable local instance d3OpenBaseDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev V0 : Semisentence ℒₒᵣ 2 := normalFormula (stage vectorNamedProvability 0)

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
def d3OpenBody (i K : V) : F V 2 :=
  let P := oneMatrix 0 (Internal.template vectorNamedProvability i K)
  let G := (⌜normalFormula d3AtGraph⌝ : F V 4).subst
    ![#'0,(SNum i).bShift.bShift,(SNum K).bShift.bShift,#'1]
  G ➝ P.subst ![#'1] ➝ P.subst ![#'0]

def d3Open (i K : V) : F V 0 := ∀' ∀' d3OpenBody i K

private def baseD3Body : Semisentence ℒₒᵣ 3 :=
  “q p K. !(normalFormula d3AtGraph) q 0 K p → !V0 K p → !V0 K q”

private theorem pa_normalD3OpenZero : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' baseD3Body := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] (∀' ∀' ∀' baseD3Body)
  simp [baseD3Body,normalFormula_eval]
  intro K p q hG hp
  have eG : (fun j => FirstOrder.Semiterm.val (standardModel M) ![q,p,K] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 3),((0:ℕ) : ClosedSemiterm ℒₒᵣ 3),#2,#1] j)) = ![q,0,K,p] := by
    funext j; fin_cases j <;> rfl
  have eP : (fun j => FirstOrder.Semiterm.val (standardModel M) ![q,p,K] Empty.elim
      (![ (#2 : ClosedSemiterm ℒₒᵣ 3),#1] j)) = ![K,p] := by
    funext j; fin_cases j <;> rfl
  have eQ : (fun j => FirstOrder.Semiterm.val (standardModel M) ![q,p,K] Empty.elim
      (![ (#2 : ClosedSemiterm ℒₒᵣ 3),#0] j)) = ![K,q] := by
    funext j; fin_cases j <;> rfl
  rw [eG,d3AtGraph_read] at hG
  rw [eP] at hp
  rw [eQ]
  change q = _ at hG
  rw [hG]
  exact vector_rankZero_D3_arithmetic K p hp

open private vectorZero_open from PropSnd.NumeralRule.PositiveHistoryOpenConsequenceZero in
open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport in
theorem native_d3Open_zero (K : V) : 𝓣open ⊢ d3Open 0 K := by
  let B : F V 3 := ⌜baseD3Body⌝
  have hp : 𝓣open ⊢ (⌜∀' ∀' ∀' baseD3Body⌝ : F V 0) :=
    (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)).mpr
      ⟨⌜pa_normalD3OpenZero.get⌝,proof_of_quote_proof _⟩
  have h : 𝓣open ⊢ ∀' ∀' ∀' B := by simpa [B] using hp
  have hs := TProof.specialize! (φ:=∀' ∀' B) h (SNum K)
  let k2 := (SNum K).bShift.bShift
  let v : Bootstrapping.SemitermVec V ℒₒᵣ 3 2 := ![#'0,#'1,k2]
  have ht : 𝓣open ⊢ ∀' ∀' (B.subst v) := by
    simpa [v,k2,Bootstrapping.SemitermVec.q] using hs
  have eG : ((Bootstrapping.Semiterm.subst v)⨟ fun j => (⌜(![(#0 : ClosedSemiterm ℒₒᵣ 3),((0:ℕ) : ClosedSemiterm ℒₒᵣ 3),#2,#1] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 3)) = ![#'0,(SNum (0:V)).bShift.bShift,k2,#'1] := by
    funext j
    fin_cases j <;> simp [v,k2,SNum,successorNumeral_zero,Bootstrapping.Semiterm.bShift]
    apply Bootstrapping.Semiterm.ext
    simp [Bootstrapping.Arithmetic.zero,qqFunc_absolute,qqFuncN_eq_qqFunc]
  have eP : ((Bootstrapping.Semiterm.subst v)⨟ fun j => (⌜(![(#2 : ClosedSemiterm ℒₒᵣ 3),#1] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 3)) = ![k2,#'1] := by
    funext j; fin_cases j <;> simp [v]
  have eQ : ((Bootstrapping.Semiterm.subst v)⨟ fun j => (⌜(![(#2 : ClosedSemiterm ℒₒᵣ 3),#0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 3)) = ![k2,#'0] := by
    funext j; fin_cases j <;> simp [v]
  have hNum (w : Bootstrapping.Semiterm V ℒₒᵣ 2) :
      (SNum K).bShift.subst ![w] = k2 := by
    let vs : Bootstrapping.SemitermVec V ℒₒᵣ 1 2 := ![w]
    apply Bootstrapping.Semiterm.ext
    change termSubst ℒₒᵣ vs.val (termBShift ℒₒᵣ (successorNumeral K)) =
      termBShift ℒₒᵣ (termBShift ℒₒᵣ (successorNumeral K))
    simp only [successorNumeral_termBShift,successorNumeral_termSubst K vs.isSemitermVec]
  have he : B.subst v = d3OpenBody 0 K := by
    simp only [B,baseD3Body,LCWQIsoGödelQuote.imply,quoteSubst,d3OpenBody,
      vectorZero_open,Bootstrapping.Semiformula.substs_imp,Bootstrapping.Semiformula.substs_substs,
      eG,eP,eQ]
    simp [hNum]
    rfl
  simpa only [d3Open,he] using ht

end
end PropSnd.NumeralRule.PositiveHistory
