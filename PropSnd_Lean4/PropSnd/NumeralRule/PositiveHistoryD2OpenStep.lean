import PropSnd.NumeralRule.PositiveHistoryD2LookupLogic
import PropSnd.NumeralRule.PositiveHistoryD2Last
import PropSnd.NumeralRule.PositiveHistoryD2JointTerminal

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment LO.Entailment.FiniteContext
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness PropSnd.Definability
open PropSnd.NumeralRule.WitnessVectorBase
open NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance d2OpenStepDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev Tm (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V:=V) (L:=ℒₒᵣ)

open private openSentGuard_shift from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof in
private theorem sent_shift (p : Tm V) :
    (openSentGuard p).shift = openSentGuard p.shift := openSentGuard_shift p

open private quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof in
private theorem andGraph_shift (r p q : Tm V) :
    (openVectorAndGraph r p q).shift = openVectorAndGraph r.shift p.shift q.shift := by
  simp [openVectorAndGraph,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed]

private theorem orAbsorb (A B : F V 0) : 𝓣open ⊢ (A ➝ B) ➝ (A ⋎ B) ➝ B := by
  classical
  cl_prover

private theorem native_last_from_succ {Γ : List (F V 0)} (i K : V) (p : Tm V)
    (hS : Γ ⊢[𝓣open] openSentGuard p) (hP : Γ ⊢[𝓣open] d3RankPred (i+1) K p) :
    Γ ⊢[𝓣open] d3FreshBranch i K p := by
  classical
  let A := d3RankPred i K p
  let B := d3FreshBranch i K p
  have hImp : Γ ⊢[𝓣open] A ➝ B := by
    apply deduct!
    apply native_last_constant i K p
    · exact FiniteContext.weakening! (fun _ h => List.mem_cons_of_mem _ h) hS
    · exact FiniteContext.by_axm! (by simp [A])
  rw [d3RankPred_succ] at hP
  exact (of'! (orAbsorb A B)) ⨀ hImp ⨀ hP

open private d3FreshBody_shift sNum_shift from PropSnd.NumeralRule.PositiveHistoryD3FreshNative in
private theorem d2FreshBody_free (i K : V) (p : Tm V) :
    (d3FreshBody i K p).free =
      openTerminalAt (SNum K) p.shift (&'0) ⋏ (∀' d3RangeQueryBody i K (&'0)) := by
  simp only [Bootstrapping.Semiformula.free,d3FreshBody_shift,freshBody_instance]

open private d3FreshBody_shift sNum_shift from PropSnd.NumeralRule.PositiveHistoryD3FreshNative in
private theorem liftAtSuccessor (i K : V) (r : Tm V) :
    d3RankPred (i+1) K r = d3RankPred i K r ⋎ (∃' d3FreshBody i K r) :=
  d3RankPred_succ i K r

private theorem underWitness {Γ : List (F V 0)} {C : F V 0} (A : F V 0)
    (h : Γ ⊢[𝓣open] C) : (A :: Γ.map (fun f => f.shift)) ⊢[𝓣open] C.shift := by
  classical
  exact FiniteContext.weakening! (fun _ hm => List.mem_cons_of_mem _ hm) (native_ctx_shift_lookup h)

open private d3FreshBody_shift from PropSnd.NumeralRule.PositiveHistoryD3FreshNative in
private theorem d3FreshBranch_shift (i K : V) (p : Tm V) :
    (d3FreshBranch i K p).shift = d3FreshBranch i K p.shift := by
  simp [d3FreshBranch,d3FreshBody_shift]

open private ctxExIntro from PropSnd.NumeralRule.WitnessTupleTypedPrepend in
open private sNum_shift from PropSnd.NumeralRule.PositiveHistoryD3FreshNative in
set_option maxHeartbeats 1200000 in
private theorem finishJoint {Γ : List (F V 0)} (i K : V) (r m n : Tm V)
    (hM : Γ ⊢[𝓣open] ∀' d3RangeQueryBody i K m)
    (hN : Γ ⊢[𝓣open] ∀' d3RangeQueryBody i K n)
    (hJ : Γ ⊢[𝓣open] openJointTerminal (SNum K) r m n)
    (hA : 𝓣open ⊢ openRankAnd i K) : Γ ⊢[𝓣open] d3RankPred (i+1) K r := by
  classical
  let R := openJointTerminalBody (SNum K) r m n
  apply native_ctx_ex_elim (Γ:=Γ) (M:=R) hJ
  let s : Tm V := &'0
  let Γ' := R.free :: Γ.map (fun f => f.shift)
  have hR : Γ' ⊢[𝓣open] openVectorAndGraph s m.shift n.shift ⋏ openMatrixTest m.shift ⋏
      openMatrixTest n.shift ⋏ openTerminalAt (SNum K) r.shift s := by
    have hh : Γ' ⊢[𝓣open] R.free := FiniteContext.by_axm! (by simp [Γ'])
    simpa only [R,openJointTerminalBody_free,sNum_shift] using hh
  have hM' : Γ' ⊢[𝓣open] ∀' d3RangeQueryBody i K m.shift := by
    simpa only [Bootstrapping.Semiformula.shift_all,d3RangeQueryBody_shift] using underWitness R.free hM
  have hN' : Γ' ⊢[𝓣open] ∀' d3RangeQueryBody i K n.shift := by
    simpa only [Bootstrapping.Semiformula.shift_all,d3RangeQueryBody_shift] using underWitness R.free hN
  have hTail := and₂! ⨀ hR
  have hTail₂ := and₂! ⨀ hTail
  have hQ := native_rankAnd_joint_range i K m.shift n.shift s
    (and₁! ⨀ hR) (and₁! ⨀ hTail) (and₁! ⨀ hTail₂) hM' hN' hA
  have hh : Γ' ⊢[𝓣open] (d3FreshBody i K r.shift).subst ![s] := by
    rw [freshBody_instance]
    exact K!_intro (and₂! ⨀ hTail₂) hQ
  have hFresh : Γ' ⊢[𝓣open] d3FreshBranch i K r.shift := ctxExIntro _ s hh
  rw [d3RankPred_shift,liftAtSuccessor]
  exact or₂! ⨀ hFresh

open private sNum_shift from PropSnd.NumeralRule.PositiveHistoryD3FreshNative in
set_option maxHeartbeats 1500000 in
private theorem joinSecond {Γ : List (F V 0)} (i K : V) (p q r m : Tm V)
    (hG : Γ ⊢[𝓣open] openVectorAndGraph r p q)
    (hT : Γ ⊢[𝓣open] openTerminalAt (SNum K) p m)
    (hM : Γ ⊢[𝓣open] ∀' d3RangeQueryBody i K m)
    (hN : Γ ⊢[𝓣open] d3FreshBranch i K q)
    (hA : 𝓣open ⊢ openRankAnd i K) : Γ ⊢[𝓣open] d3RankPred (i+1) K r := by
  classical
  let Q := d3FreshBody i K q
  apply native_ctx_ex_elim (Γ:=Γ) (M:=Q) hN
  let n : Tm V := &'0
  let Γ' := Q.free :: Γ.map (fun f => f.shift)
  have hN' : Γ' ⊢[𝓣open] openTerminalAt (SNum K) q.shift n ⋏ (∀' d3RangeQueryBody i K n) := by
    have hh : Γ' ⊢[𝓣open] Q.free := FiniteContext.by_axm! (by simp [Γ'])
    simpa only [Q,d2FreshBody_free] using hh
  have hG' : Γ' ⊢[𝓣open] openVectorAndGraph r.shift p.shift q.shift := by
    simpa only [andGraph_shift] using underWitness Q.free hG
  have hT' : Γ' ⊢[𝓣open] openTerminalAt (SNum K) p.shift m.shift := by
    simpa only [openTerminalAt_shift,sNum_shift] using underWitness Q.free hT
  have hM' : Γ' ⊢[𝓣open] ∀' d3RangeQueryBody i K m.shift := by
    simpa only [Bootstrapping.Semiformula.shift_all,d3RangeQueryBody_shift] using underWitness Q.free hM
  have hJ : Γ' ⊢[𝓣open] openJointTerminal (SNum K) r.shift m.shift n :=
    (of'! (native_jointTerminal_quote (SNum K) p.shift q.shift r.shift m.shift n))
      ⨀ hG' ⨀ hT' ⨀ (and₁! ⨀ hN')
  rw [d3RankPred_shift]
  exact finishJoint i K r.shift m.shift n hM' (and₂! ⨀ hN') hJ hA

set_option maxHeartbeats 1500000 in
private theorem joinFirst {Γ : List (F V 0)} (i K : V) (p q r : Tm V)
    (hG : Γ ⊢[𝓣open] openVectorAndGraph r p q)
    (hM : Γ ⊢[𝓣open] d3FreshBranch i K p)
    (hN : Γ ⊢[𝓣open] d3FreshBranch i K q)
    (hA : 𝓣open ⊢ openRankAnd i K) : Γ ⊢[𝓣open] d3RankPred (i+1) K r := by
  classical
  let P := d3FreshBody i K p
  apply native_ctx_ex_elim (Γ:=Γ) (M:=P) hM
  let m : Tm V := &'0
  let Γ' := P.free :: Γ.map (fun f => f.shift)
  have hM' : Γ' ⊢[𝓣open] openTerminalAt (SNum K) p.shift m ⋏ (∀' d3RangeQueryBody i K m) := by
    have hh : Γ' ⊢[𝓣open] P.free := FiniteContext.by_axm! (by simp [Γ'])
    simpa only [P,d2FreshBody_free] using hh
  have hG' : Γ' ⊢[𝓣open] openVectorAndGraph r.shift p.shift q.shift := by
    simpa only [andGraph_shift] using underWitness P.free hG
  have hN' : Γ' ⊢[𝓣open] d3FreshBranch i K q.shift := by
    simpa only [d3FreshBranch_shift] using underWitness P.free hN
  rw [d3RankPred_shift]
  exact joinSecond i K p.shift q.shift r.shift m hG' (and₁! ⨀ hM') (and₂! ⨀ hM') hN' hA

theorem native_open_rankAnd_step_context (i K : V) (p q r : Tm V) (hA : 𝓣open ⊢ openRankAnd i K) :
    [d3RankPred (i+1) K q,d3RankPred (i+1) K p,openSentGuard q,
      openSentGuard p,openVectorAndGraph r p q] ⊢[𝓣open] d3RankPred (i+1) K r := by
  classical
  let Γ := [d3RankPred (i+1) K q,d3RankPred (i+1) K p,openSentGuard q,
    openSentGuard p,openVectorAndGraph r p q]
  have hSp : Γ ⊢[𝓣open] openSentGuard p := FiniteContext.by_axm! (by simp [Γ])
  have hSq : Γ ⊢[𝓣open] openSentGuard q := FiniteContext.by_axm! (by simp [Γ])
  have hP : Γ ⊢[𝓣open] d3RankPred (i+1) K p := FiniteContext.by_axm! (by simp [Γ])
  have hQ : Γ ⊢[𝓣open] d3RankPred (i+1) K q := FiniteContext.by_axm! (by simp [Γ])
  have hG : Γ ⊢[𝓣open] openVectorAndGraph r p q := FiniteContext.by_axm! (by simp [Γ])
  exact joinFirst i K p q r hG (native_last_from_succ i K p hSp hP)
    (native_last_from_succ i K q hSq hQ) hA

set_option maxHeartbeats 2400000 in
theorem native_open_rankAnd_step (i K : V) (hA : 𝓣open ⊢ openRankAnd i K) :
    𝓣open ⊢ openRankAnd (i+1) K := by
  classical
  apply native_close_three (openRankAndBody (i+1) K) (openRankAndBody_shift (i+1) K)
  rw [openRankAndBody_instance]
  exact deduct'! (deduct! (deduct! (deduct! (deduct!
    (native_open_rankAnd_step_context i K (&'0) (&'1) (&'2) hA)))))

end
end PropSnd.NumeralRule.PositiveHistory
