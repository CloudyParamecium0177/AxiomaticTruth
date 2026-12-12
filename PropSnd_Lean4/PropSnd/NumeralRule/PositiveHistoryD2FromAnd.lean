import PropSnd.NumeralRule.PositiveHistoryD2OpenZero
import PropSnd.NumeralRule.PositiveHistoryPositiveChecker
import PropSnd.NumeralRule.PositiveHistoryInitLow
import PropSnd.NumeralRule.NativeLobD2Instance

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment LO.Entailment.FiniteContext
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.Definability
open WitnessVectorBase NamedEncode NativeFixedNormalize NativeLobFixedInstances NativeLobD2Instance
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V

private def andSigma : 𝚺₁.Semisentence 3 :=
  .mkSigma “z a b. ∃ t, !pairDef t a b ∧ !((Program.conj (.fst .arg) (.snd .arg)).graph) z t”

theorem nativeAndGraphInstance (p q : V) :
    𝓣open ⊢ openVectorAndGraph (SNum (Code.and p q)) (SNum p) (SNum q) := by
  have e : andSigma.val = vectorAndGraph := rfl
  have hs : Hierarchy 𝚺 1 vectorAndGraph := by
    rw [←e]
    cases andSigma with | mkSigma _ h => exact h
  exact sigmaIII hs _ _ _ ((vectorAndGraph_read _).mpr rfl)

open private trueSigmaPair from PropSnd.NumeralRule.NativeInRangeCertificate in
open private qfVal from PropSnd.NumeralRule.NativeLobBaseIntrospection in
open private vectorProvSigma vectorProvSigma_literal from PropSnd.NumeralRule.PositiveHistoryPositiveChecker in
theorem nativeVectorProvInstance (K c : V) (h : VBase K c) :
    𝓣open ⊢ openVectorCheck (SNum K) (SNum c) := by
  have hs : Hierarchy 𝚺 1 vectorNamedProvability := by
    rw [←vectorProvSigma_literal]
    cases vectorProvSigma with | mkSigma _ h => exact h
  have H := trueSigmaPair hs K c h
  rw [qfVal] at H
  exact (tprovable_iff_provable (V:=V) (L:=ℒₒᵣ) (T:=𝗣𝗔)).mpr H

open private vector_conj_projection from PropSnd.NumeralRule.PositiveHistoryInitLow in
theorem vectorD2Ordinary (K p q : V) (hp : Sent p) (hq : Sent q) :
    VBase K (Code.imp (Code.and p (Code.imp p q)) q) := by
  let a := Code.imp p q
  let A := Code.and p a
  have hA : Sent A := sentAnd _ _ hp (sentImp _ _ hp hq)
  apply (vector_base_deduction hA).mp
  have H : VBase (concat K A) A := vector_base_axiom K A
  exact vector_base_mp
    (vector_base_mp (vector_conj_projection (concat K A) p a false) H)
    (vector_base_mp (vector_conj_projection (concat K A) p a true) H)

theorem native_literalD2_of_openRankAnd (i K p q : V) (hp : Sent p) (hq : Sent q)
    (hAnd : 𝓣open ⊢ openRankAnd i K) :
    𝓣open ⊢ d3RankPred i K (SNum (Code.imp p q)) ➝
      d3RankPred i K (SNum p) ➝ d3RankPred i K (SNum q) := by
  classical
  let a := Code.imp p q
  let A := Code.and p a
  let C := Code.imp A q
  let Γ := [d3RankPred i K (SNum p),d3RankPred i K (SNum a)]
  have H := TProof.specialize₃! (φ:=openRankAndBody i K) hAnd (SNum p) (SNum a) (SNum A)
  rw [openRankAndBody_instance] at H
  have hJ : Γ ⊢[𝓣open] d3RankPred i K (SNum A) :=
    (of'! H) ⨀ (of'! (nativeAndGraphInstance p a)) ⨀ (of'! (S0_instance p hp)) ⨀
      (of'! (S0_instance a (sentImp _ _ hp hq))) ⨀
      (FiniteContext.by_axm! (by simp [Γ])) ⨀ (FiniteContext.by_axm! (by simp [Γ]))
  have hX : Γ ⊢[𝓣open] openImpGraph (SNum C) (SNum A) (SNum q) := of'! (I0_instance A q)
  have hB : Γ ⊢[𝓣open] openVectorCheck (SNum K) (SNum C) :=
    of'! (nativeVectorProvInstance K C (vectorD2Ordinary K p q hp hq))
  exact deduct'! (deduct! (native_d3_consequence_use i K (SNum A) (SNum q) (SNum C)
    hJ hX (of'! (S0_instance q hq)) hB))

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
theorem native_encodedD2_of_openRankAnd (i K p q : V) (hp : Sent p) (hq : Sent q)
    (hAnd : 𝓣open ⊢ openRankAnd i K) :
    (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula (Code.imp
      (Internal.atCode vectorNamedProvability i K (Code.imp p q))
      (Code.imp (Internal.atCode vectorNamedProvability i K p)
        (Internal.atCode vectorNamedProvability i K q)))) := by
  have h := (tprovable_iff_provable (V:=V) (L:=ℒₒᵣ) (T:=𝗣𝗔)).mp
    (native_literalD2_of_openRankAnd i K p q hp hq hAnd)
  have ex (a : V) : (d3RankPred i K (SNum a)).val =
      encodeFormula (Internal.atCode vectorNamedProvability i K a) :=
    instantiate_encodeFormula 0 a (Internal.template vectorNamedProvability i K)
  simpa only [Bootstrapping.Semiformula.imp_def,Bootstrapping.Semiformula.val_or,
    Bootstrapping.Semiformula.val_neg,ex,encode_imp,(encode_signed _).2.2] using h

end
end PropSnd.NumeralRule.PositiveHistory
