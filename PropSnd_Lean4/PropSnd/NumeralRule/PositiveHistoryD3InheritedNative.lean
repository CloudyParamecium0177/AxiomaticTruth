import PropSnd.NumeralRule.PositiveHistoryD3InheritedQuote
import PropSnd.NumeralRule.PositiveHistoryD3FreshNative

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment LO.Entailment.FiniteContext
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness PropSnd.Definability
open PropSnd.NumeralRule.WitnessVectorBase
open NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance d3InheritedNativeDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev Tm (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V:=V) (L:=ℒₒᵣ)

private def inheritFirstOpen (H : F V 2) : F V 1 :=
  H.shift.subst ![#'0,(&'0).bShift]

open private quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof in
open private sNum_shift from PropSnd.NumeralRule.PositiveHistoryD3FreshNative in
private theorem d3Inherited_open_exact (i K : V) (p q : Tm V) :
    (inheritFirstOpen (d3InheritedNativeBody i K p q)).free =
      d3AtNative i K p.shift.shift (&'1) ⋏
      openImpGraph (&'0) (&'1) q.shift.shift ⋏
      openSentGuard q.shift.shift ⋏ openVectorCheck (SNum K) (&'0) := by
  simp [d3InheritedNativeBody,d3AtNative,openImpGraph,openSentGuard,openVectorCheck,
    inheritFirstOpen,Bootstrapping.Semiformula.free,
    Bootstrapping.Semiformula.shift_substs,Bootstrapping.Semiformula.substs_substs,
    quote_shift_fixed,sNum_shift,←Bootstrapping.Semiterm.bShift_shift_comm]

set_option maxHeartbeats 1800000 in
theorem native_d3_inherited_branch (i K : V) (p q : Tm V) (hD : 𝓣open ⊢ d3Open i K) :
    [d3AtSuccNative i K p q] ⊢[𝓣open] d3RankPred i K p ➝ d3RankPred (i+1) K q := by
  classical
  apply deduct!
  let A := d3RankPred i K p
  let S := d3AtSuccNative i K p q
  let Γ := [A,S]
  let H := d3InheritedNativeBody i K p q
  have hS : Γ ⊢[𝓣open] S := FiniteContext.by_axm! (by simp [Γ])
  have hE : Γ ⊢[𝓣open] ∃' ∃' H := (of'! (native_d3InheritedQuote i K p q)) ⨀ hS
  change Γ ⊢[𝓣open] d3RankPred (i+1) K q
  apply native_ctx_ex_elim hE
  let Γ₁ := ((∃' H) : F V 1).free :: Γ.map (fun f => f.shift)
  have hE' : Γ₁ ⊢[𝓣open] ∃' inheritFirstOpen H := by
    have hh : Γ₁ ⊢[𝓣open] ((∃' H) : F V 1).free := FiniteContext.by_axm! (by simp [Γ₁])
    simpa [Bootstrapping.Semiformula.free,inheritFirstOpen,Bootstrapping.SemitermVec.q] using hh
  apply native_ctx_ex_elim hE'
  let Γ₂ := (inheritFirstOpen H).free :: Γ₁.map (fun f => f.shift)
  let u : Tm V := &'1
  let c : Tm V := &'0
  have hInputs : Γ₂ ⊢[𝓣open] d3AtNative i K p.shift.shift u ⋏
      openImpGraph c u q.shift.shift ⋏
      openSentGuard q.shift.shift ⋏ openVectorCheck (SNum K) c := by
    have hh : Γ₂ ⊢[𝓣open] (inheritFirstOpen H).free := FiniteContext.by_axm! (by simp [Γ₂])
    rw [d3Inherited_open_exact] at hh
    exact hh
  have hP : Γ₂ ⊢[𝓣open] d3RankPred i K p.shift.shift := by
    have hh : Γ₂ ⊢[𝓣open] A.shift.shift := FiniteContext.by_axm! (by simp [Γ₂,Γ₁,Γ])
    simpa [A,d3RankPred_shift] using hh
  have hU := native_d3_open_use i K p.shift.shift u hD (and₁! ⨀ hInputs) hP
  have hu : Γ₂ ⊢[𝓣open] d3RankPred (i+1) K u := by
    rw [d3RankPred_succ]
    exact or₁! ⨀ hU
  have hTail := and₂! ⨀ hInputs
  have hTail₂ := and₂! ⨀ hTail
  have hQ := native_d3_consequence_use (i+1) K u q.shift.shift c hu
    (and₁! ⨀ hTail) (and₁! ⨀ hTail₂) (and₂! ⨀ hTail₂)
  simpa only [d3RankPred_shift] using hQ

end
end PropSnd.NumeralRule.PositiveHistory
