import PropSnd.NumeralRule.PositiveHistoryD3NativeQuote
import PropSnd.NumeralRule.PositiveHistoryD3LookupLogic

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment LO.Entailment.FiniteContext
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness PropSnd.Definability
open PropSnd.NumeralRule.WitnessVectorBase
open NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance d3FreshNativeDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev Tm (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V:=V) (L:=ℒₒᵣ)

private theorem sNum_shift (K : V) : (SNum K).shift = SNum K := by
  apply Bootstrapping.Semiterm.ext
  exact successorNumeral_termShift K

open private quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof in
theorem d3WitnessNative_shift (i K : V) (m n : Tm V) :
    (d3WitnessNative i K m n).shift = d3WitnessNative i K m.shift n.shift := by
  simp [d3WitnessNative,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed,sNum_shift]

open private quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof in
theorem d3AtSuccNative_shift (i K : V) (p q : Tm V) :
    (d3AtSuccNative i K p q).shift = d3AtSuccNative i K p.shift q.shift := by
  simp [d3AtSuccNative,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed,sNum_shift]

open private quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof in
theorem openTerminalAt_shift (K p m : Tm V) :
    (openTerminalAt K p m).shift = openTerminalAt K.shift p.shift m.shift := by
  simp [openTerminalAt,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed]

open private quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof in
theorem d3WitnessBody_free (i K : V) (m q : Tm V) :
    (d3WitnessBody i K m q).free =
      d3WitnessNative i K m.shift (&'0) ⋏ openTerminalAt (SNum K) q.shift (&'0) := by
  simp [d3WitnessBody,d3WitnessNative,openTerminalAt,Bootstrapping.Semiformula.free,
    Bootstrapping.Semiformula.shift_substs,quote_shift_fixed,sNum_shift,
    ←Bootstrapping.Semiterm.bShift_shift_comm,Bootstrapping.Semiformula.substs_substs]

open private openTerminalMatrix openQuery from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof in
def d3FreshBody (i K : V) (p : Tm V) : F V 1 :=
  openTerminalMatrix (SNum K) p ⋏ openQuery (Internal.template vectorNamedProvability i K)

def d3FreshBranch (i K : V) (p : Tm V) : F V 0 := ∃' d3FreshBody i K p

open private openSuccessor_instance from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof in
open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
theorem d3RankPred_succ (i K : V) (p : Tm V) :
    d3RankPred (i+1) K p = d3RankPred i K p ⋎ d3FreshBranch i K p := by
  have e : oneMatrix 0 (Internal.template vectorNamedProvability (i+1) K) =
      openSuccessor K (Internal.template vectorNamedProvability i K) := by
    apply Bootstrapping.Semiformula.ext
    exact openSuccessor_exact i K
  unfold d3RankPred
  rw [e,openSuccessor_instance]
  rfl

open private openTerminalMatrix openQuery quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof in
open private oneMatrix_closed from PropSnd.NumeralRule.WitnessTupleActualPrepend in
private theorem d3FreshBody_shift (i K : V) (p : Tm V) :
    (d3FreshBody i K p).shift = d3FreshBody i K p.shift := by
  simp [d3FreshBody,openQuery,openTerminalMatrix,Bootstrapping.Semiformula.shift_substs,
    quote_shift_fixed,sNum_shift,←Bootstrapping.Semiterm.bShift_shift_comm,
    oneMatrix_closed (Internal.only_template vectorNamedProvability K i)]

open private openTerminalMatrix openQuery from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof in
private theorem d3FreshBody_instance (i K : V) (p m : Tm V) :
    (d3FreshBody i K p).subst ![m] =
      openTerminalAt (SNum K) p m ⋏ (∀' d3RangeQueryBody i K m) := by
  simp [d3FreshBody,openTerminalMatrix,openTerminalAt,Bootstrapping.Semiformula.substs_substs,
    openQuery,d3RangeQueryBody,Bootstrapping.SemitermVec.q]

open private d3RangeQueryBody_instance from PropSnd.NumeralRule.PositiveHistoryD3LookupLogic in
private theorem d3RangeQueryBody_free (i K : V) (m : Tm V) :
    (d3RangeQueryBody i K m).free = d3RangeNative m.shift (&'0) ➝ d3RankPred i K (&'0) := by
  simp only [Bootstrapping.Semiformula.free,d3RangeQueryBody_shift,d3RangeQueryBody_instance]

-- The fresh native branch preserves the precise output rank. Witness
-- names are shifted at each ∃ elimination; no evaluation of the
-- internal payload occurs in this proof.
open private ctxExIntro from PropSnd.NumeralRule.WitnessTupleTypedPrepend in
set_option maxHeartbeats 5000000 in
theorem native_d3_fresh_branch (i K : V) (p q : Tm V) (hD : 𝓣open ⊢ d3Open i K) :
    [d3AtSuccNative i K p q] ⊢[𝓣open] d3FreshBranch i K p ➝ d3FreshBranch i K q := by
  classical
  apply deduct!
  let S := d3AtSuccNative i K p q
  let P := d3FreshBody i K p
  let Q := d3FreshBody i K q
  let Γ : List (F V 0) := [∃' P,S]
  change Γ ⊢[𝓣open] ∃' Q
  apply native_ctx_ex_elim (Γ:=Γ) (M:=P) (by exact FiniteContext.by_axm! (by simp [Γ]))
  let m : Tm V := &'0
  let Γ₁ := P.free :: Γ.map (fun f => f.shift)
  have ePM : P.free = openTerminalAt (SNum K) p.shift m ⋏ (∀' d3RangeQueryBody i K m) := by
    simp [P,m,Bootstrapping.Semiformula.free,d3FreshBody_shift,d3FreshBody_instance]
  let R := d3WitnessBody i K m q.shift
  have hS : Γ₁ ⊢[𝓣open] d3AtSuccNative i K p.shift q.shift := by
    apply FiniteContext.by_axm!
    simp [Γ₁,Γ,S,d3AtSuccNative_shift]
  have hT : Γ₁ ⊢[𝓣open] openTerminalAt (SNum K) p.shift m := by
    have h : Γ₁ ⊢[𝓣open] P.free := FiniteContext.by_axm! (by simp [Γ₁])
    rw [ePM] at h
    exact and₁! ⨀ h
  have hEx : Γ₁ ⊢[𝓣open] ∃' R :=
    (of'! (native_d3WitnessTotal i K p.shift q.shift m)) ⨀ hS ⨀ hT
  apply native_ctx_ex_elim hEx
  let n : Tm V := &'0
  let Γ₂ := R.free :: Γ₁.map (fun f => f.shift)
  have eR : R.free = d3WitnessNative i K m.shift n ⋏ openTerminalAt (SNum K) q.shift.shift n := by
    exact d3WitnessBody_free i K m q.shift
  have hN : Γ₂ ⊢[𝓣open] openTerminalAt (SNum K) q.shift.shift n := by
    have h : Γ₂ ⊢[𝓣open] R.free := FiniteContext.by_axm! (by simp [Γ₂])
    rw [eR] at h
    exact and₂! ⨀ h
  have hQry : Γ₂ ⊢[𝓣open] ∀' d3RangeQueryBody i K n := by
    apply TProof.generalize! (Γ:=Γ₂) (φ:=d3RangeQueryBody i K n)
    -- shift all prior free names to make room for the queried value
    let v : Tm V := &'0
    let Δ := d3RangeNative n.shift v :: Γ₂.map (fun f => f.shift)
    rw [d3RangeQueryBody_free]
    apply deduct!
    change Δ ⊢[𝓣open] d3RankPred i K v
    have hR : Δ ⊢[𝓣open] d3WitnessNative i K m.shift.shift n.shift := by
      have h : Δ ⊢[𝓣open] R.free.shift := FiniteContext.by_axm! (by simp [Δ,Γ₂])
      rw [eR] at h
      simp only [Bootstrapping.Semiformula.shift_and,d3WitnessNative_shift] at h
      exact and₁! ⨀ h
    have hV : Δ ⊢[𝓣open] d3RangeNative n.shift v := FiniteContext.by_axm! (by simp [Δ])
    have hL := (of'! (native_d3Lookup i K m.shift.shift n.shift v)) ⨀ hR ⨀ hV
    have hOld : Δ ⊢[𝓣open] ∀' d3RangeQueryBody i K m.shift.shift := by
      have h : Δ ⊢[𝓣open] P.free.shift.shift := FiniteContext.by_axm! (by simp [Δ,Γ₂,Γ₁])
      rw [ePM] at h
      simp only [Bootstrapping.Semiformula.shift_and,Bootstrapping.Semiformula.shift_all,
        d3RangeQueryBody_shift] at h
      exact and₂! ⨀ h
    exact native_d3_lookup_elim i K m.shift.shift v hOld hL hD
  have hh : Γ₂ ⊢[𝓣open] (d3FreshBody i K q.shift.shift).subst ![n] := by
    rw [d3FreshBody_instance]
    exact K!_intro hN hQry
  change Γ₂ ⊢[𝓣open] (∃' Q).shift.shift
  simpa [Q,Bootstrapping.Semiformula.shift_ex,d3FreshBody_shift] using ctxExIntro (d3FreshBody i K q.shift.shift) n hh

end
end PropSnd.NumeralRule.PositiveHistory
