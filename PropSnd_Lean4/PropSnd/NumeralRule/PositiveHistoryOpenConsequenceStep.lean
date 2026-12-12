import PropSnd.NumeralRule.PositiveHistoryOpenFreshProof
import PropSnd.NumeralRule.PositiveHistoryOpenCloseThree

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment LO.Entailment.FiniteContext
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness PropSnd.Definability
open PropSnd.NumeralRule.NamedEncode PropSnd.NumeralRule.WitnessVectorBase
open NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance openConsequenceDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V:=V) (L:=ℒₒᵣ)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
def openConsequenceBody (K P : V) : F V 3 :=
  let B := (⌜normalFormula vectorNamedProvability⌝ : F V 2).subst
    ![(SNum K).bShift.bShift.bShift,#'2]
  let S := (⌜normalFormula sentenceDef⌝ : F V 1).subst ![#'1]
  let G := (⌜normalFormula vectorImpGraph⌝ : F V 3).subst ![#'2,#'0,#'1]
  B ➝ S ➝ G ➝ ((oneMatrix 0 P).subst ![#'0] ➝ (oneMatrix 0 P).subst ![#'1])

def openConsequence (K P : V) : F V 0 := ∀' ∀' ∀' openConsequenceBody K P

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
private theorem openConsequenceBody_instance (K P : V) (p q a : Bootstrapping.Term V ℒₒᵣ) :
    (openConsequenceBody K P).subst ![p,q,a] =
      openVectorCheck (SNum K) a ➝ openSentGuard q ➝ openImpGraph a p q ➝
        ((oneMatrix 0 P).subst ![p] ➝ (oneMatrix 0 P).subst ![q]) := by
  simp [openConsequenceBody,openVectorCheck,openSentGuard,openImpGraph,
    Bootstrapping.Semiformula.substs_substs]
  rw [Bootstrapping.Semiterm.bShift_substs_succ (L:=ℒₒᵣ),Bootstrapping.Semiterm.bShift_substs_succ (L:=ℒₒᵣ)]
  simp

open private oneMatrix_closed from PropSnd.NumeralRule.WitnessTupleActualPrepend in
open private quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof in
private theorem openConsequenceBody_shift {K P : V} (h : Only 0 P) :
    (openConsequenceBody K P).shift = openConsequenceBody K P := by
  have hs : (SNum K).shift = SNum K := by
    apply Bootstrapping.Semiterm.ext
    exact successorNumeral_termShift K
  simp [openConsequenceBody,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed,
    oneMatrix_closed h,←Bootstrapping.Semiterm.bShift_shift_comm,hs]

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
theorem native_open_consequence_step (i K : V)
    (h : 𝓣open ⊢ openConsequence K (Internal.template vectorNamedProvability i K)) :
    𝓣open ⊢ openConsequence K (Internal.template vectorNamedProvability (i+1) K) := by
  classical
  let P := Internal.template vectorNamedProvability i K
  let N := Internal.template vectorNamedProvability (i+1) K
  let p : Bootstrapping.Term V ℒₒᵣ := &'0
  let q : Bootstrapping.Term V ℒₒᵣ := &'1
  let a : Bootstrapping.Term V ℒₒᵣ := &'2
  let Γ := [openImpGraph a p q,openSentGuard q,openVectorCheck (SNum K) a]
  have h' : 𝓣open ⊢ (openConsequenceBody K P).subst ![p,q,a] :=
    TProof.specialize₃! (φ:=openConsequenceBody K P) h p q a
  rw [openConsequenceBody_instance] at h'
  have hc : Γ ⊢[𝓣open] (oneMatrix 0 P).subst ![p] ➝ (oneMatrix 0 P).subst ![q] :=
    (of'! h') ⨀ (by exact FiniteContext.by_axm! (by simp [Γ])) ⨀
      (by exact FiniteContext.by_axm! (by simp [Γ])) ⨀ (by exact FiniteContext.by_axm! (by simp [Γ]))
  have ht := native_open_successor_postcompose K P p q a hc
  have e : oneMatrix 0 N = openSuccessor K P := by
    apply Bootstrapping.Semiformula.ext
    exact openSuccessor_exact i K
  rw [←e] at ht
  have hn : 𝓣open ⊢ (openConsequenceBody K N).subst ![p,q,a] := by
    rw [openConsequenceBody_instance]
    exact deduct'! (deduct! (deduct! ht))
  exact native_close_three (openConsequenceBody K N)
    (openConsequenceBody_shift (Internal.only_template vectorNamedProvability K (i+1))) hn

end
end PropSnd.NumeralRule.PositiveHistory
