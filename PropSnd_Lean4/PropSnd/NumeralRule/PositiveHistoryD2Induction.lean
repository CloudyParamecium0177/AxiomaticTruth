import PropSnd.NumeralRule.PositiveHistoryD2FromAnd
import PropSnd.NumeralRule.PositiveHistoryOpenConsequenceInduction

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.Definability
open WitnessVectorBase NamedEncode NativeAbstraction NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n

private def jointRankRaw (cS cJ p : V) : V :=
  let J := Bootstrapping.subst ℒₒᵣ ((^#2) ∷ (^#0) ∷ (^#1) ∷ 0) cJ
  let S₀ := Bootstrapping.subst ℒₒᵣ ((^#0) ∷ 0) cS
  let S₁ := Bootstrapping.subst ℒₒᵣ ((^#1) ∷ 0) cS
  let A := abstractFree 0 0 (encodeFormula p)
  let A₀ := Bootstrapping.subst ℒₒᵣ ((^#0) ∷ 0) A
  let A₁ := Bootstrapping.subst ℒₒᵣ ((^#1) ∷ 0) A
  let A₂ := Bootstrapping.subst ℒₒᵣ ((^#2) ∷ 0) A
  let body := Bootstrapping.imp ℒₒᵣ J (Bootstrapping.imp ℒₒᵣ S₀
    (Bootstrapping.imp ℒₒᵣ S₁ (Bootstrapping.imp ℒₒᵣ A₀ (Bootstrapping.imp ℒₒᵣ A₁ A₂))))
  qqAll (qqAll (qqAll body))

private def jointRankCode (p : V) : V :=
  jointRankRaw (⌜normalFormula sentenceDef⌝ : F V 1).val
    (⌜normalFormula vectorAndGraph⌝ : F V 3).val p

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
private theorem jointRankCode_exact (i K : V) :
    jointRankCode (Internal.template vectorNamedProvability i K) = (openRankAnd i K).val := by
  simp [jointRankCode,jointRankRaw,openRankAnd,openRankAndBody,oneMatrix,
    Bootstrapping.Semiformula.imp_def,Bootstrapping.Semiterm.bvar,Bootstrapping.imp]

private instance jointRankRawDefinable : Language.DefinableFunction₃ ℒₒᵣ (jointRankRaw : V → V → V → V) := by
  letI : Language.DefinableFunction₂ ℒₒᵣ (Bootstrapping.subst ℒₒᵣ : V → V → V) := fromSigma
  letI : Language.DefinableFunction₂ ℒₒᵣ (Bootstrapping.imp ℒₒᵣ : V → V → V) := fromSigma
  letI : Language.DefinableFunction₃ ℒₒᵣ (abstractFree : V → V → V → V) := fromSigma
  letI : Language.DefinableFunction₁ ℒₒᵣ (encodeFormula : V → V) := fromSigma
  letI : Language.DefinableFunction₁ ℒₒᵣ (qqAll : V → V) := fromSigma
  unfold jointRankRaw
  arith_def

private instance jointRankCodeDefinable : Language.DefinableFunction₁ ℒₒᵣ (jointRankCode : V → V) :=
  Language.DefinableFunction₃.comp (F := jointRankRaw)
    (Language.DefinableFunction.const (⌜normalFormula sentenceDef⌝ : F V 1).val)
    (Language.DefinableFunction.const (⌜normalFormula vectorAndGraph⌝ : F V 3).val)
    (Language.DefinableFunction.projection 0)

open private vectorTemplateDefinable from PropSnd.NumeralRule.PositiveHistoryOpenConsequenceInduction in
theorem native_openRankAnd_all_of_step (i K : V)
    (hs : ∀ j : V, (𝓣open ⊢ openRankAnd j K) → 𝓣open ⊢ openRankAnd (j+1) K) :
    𝓣open ⊢ openRankAnd i K := by
  have H (j : V) : (𝗣𝗔 : ArithmeticTheory).Provable (jointRankCode (Internal.template vectorNamedProvability j K)) ↔
      𝓣open ⊢ openRankAnd j K := by
    rw [jointRankCode_exact]
    exact (tprovable_iff_provable (V:=V) (L:=ℒₒᵣ) (T:=𝗣𝗔)).symm
  apply (H i).mp
  induction i using paInd
  · letI : 𝚺₁-Function₂ (Internal.template vectorNamedProvability : V → V → V) :=
      vectorTemplateDefinable
    letI : Language.DefinableFunction₂ ℒₒᵣ
          (Internal.template vectorNamedProvability : V → V → V) := fromSigma
    letI : Language.DefinablePred ℒₒᵣ ((𝗣𝗔 : ArithmeticTheory).Provable (V:=V)) := fromSigma
    have ht : Language.DefinableFunction₁ ℒₒᵣ (fun j : V => Internal.template vectorNamedProvability j K) :=
      Language.DefinableFunction₂.comp (F := Internal.template vectorNamedProvability)
        (Language.DefinableFunction.projection 0) (Language.DefinableFunction.const K)
    have hc : Language.DefinableFunction₁ ℒₒᵣ
        (fun j : V => jointRankCode (Internal.template vectorNamedProvability j K)) :=
      Language.DefinableFunction₁.comp (F := jointRankCode) ht
    exact Language.DefinablePred.comp (P := (𝗣𝗔 : ArithmeticTheory).Provable) hc
  case z => exact (H _).mpr (native_openRankAnd_zero K)
  case step j hj => exact (H _).mpr (hs j ((H _).mp hj))

theorem native_encodedD2_all_of_rankAnd_step (i K p q : V) (hp : Sent p) (hq : Sent q)
    (hs : ∀ j : V, (𝓣open ⊢ openRankAnd j K) → 𝓣open ⊢ openRankAnd (j+1) K) :
    (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula (Code.imp
      (Internal.atCode vectorNamedProvability i K (Code.imp p q))
      (Code.imp (Internal.atCode vectorNamedProvability i K p)
        (Internal.atCode vectorNamedProvability i K q)))) :=
  native_encodedD2_of_openRankAnd i K p q hp hq (native_openRankAnd_all_of_step i K hs)

end
end PropSnd.NumeralRule.PositiveHistory
