import PropSnd.NumeralRule.NativeJointAllPointPR
import PropSnd.NumeralRule.NativeJointProjectHypPR
import PropSnd.NumeralRule.NativeRankAndUsePR
import PropSnd.NumeralRule.NativeContextMPPR
import PropSnd.NumeralRule.PositiveHistoryD2LookupLogic

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeContextMPPR
  NativeFixedNormalize PositiveHistory
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
set_option maxHeartbeats 1400000
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev FDeep (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (m : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ m
private abbrev TDeep (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :=
  Bootstrapping.Term V ℒₒᵣ

private def axQ (S p : Program) : Program :=
  .plus (.pair (.ins p S) (.pair .zero p)) .one

/-- One of the two actual universally quantified range hypotheses.
Input ⟪Γ,M,t,d_range⟫. -/
def deepQueryUseP : Program :=
  let Γ := Program.fst .arg
  let M := Program.fst (.snd .arg)
  let t := Program.fst (.snd (.snd .arg))
  let d := Program.snd (.snd (.snd .arg))
  let Q := .plus (.pair (.constant 6) M) .one
  let R := .call substs1P (.pair t M)
  let S := .ins R Γ
  let u := .call nativeJointAllPointP (.pair S (.pair M (.pair t (axQ S Q))))
  .call contextApplyP (.pair Γ (.pair (.pair u R) d))

attribute [local irreducible] substs1P nativeJointAllPointP contextApplyP in
theorem deepQueryUseP_checked {Γ M t a b d : V}
    (hΓ : IsFormulaSet ℒₒᵣ Γ) (hM : IsSemiformula ℒₒᵣ 1 M) (ht : IsTerm ℒₒᵣ t)
    (ha : IsFormula ℒₒᵣ a) (hb : IsFormula ℒₒᵣ b)
    (hm : neg ℒₒᵣ (^∀ M) ∈ Γ) (e : substs1 ℒₒᵣ t M = neg ℒₒᵣ a ^⋎ b)
    (hd : PA.DerivationOf d (insert a Γ)) :
    let z := deepQueryUseP.eval ⟪Γ,M,t,d⟫
    π₂ z = b ∧ PA.DerivationOf (π₁ z) (insert b Γ) := by
  let Q := ^∀ M
  let R := substs1 ℒₒᵣ t M
  let S := insert R Γ
  let w := axL (insert Q S) Q
  let u := nativeJointAllPointP.eval ⟪S,M,t,w⟫
  have hQ : IsFormula ℒₒᵣ Q := by simp [Q,hM]
  have hR : IsFormula ℒₒᵣ R := hM.substs1 ht
  have hS : IsFormulaSet ℒₒᵣ S := by simp [S,hR,hΓ]
  have hw : PA.DerivationOf w (insert Q S) :=
    ⟨by simp [w],Theory.Derivation.axL (by simp [hQ,hS]) (by simp) (by simp [S,Q,hm])⟩
  have hu : PA.DerivationOf u S := nativeJointAllPointP_checked hS hM ht (by simp [S,R]) hw
  have h1 : fstIdx u ⊆ insert (neg ℒₒᵣ a ^⋎ b) Γ := by
    rw [hu.1]
    rw [show S = insert (neg ℒₒᵣ a ^⋎ b) Γ from congrArg (fun t=>insert t Γ) e]
  have h2 : fstIdx d ⊆ insert a Γ := by rw [hd.1]
  have hh := contextApplyP_checked ha hb hΓ hu.2 h1 hd.2 h2
  have eR : substs1P.eval ⟪t,M⟫ = R := substs1P_exact ht hM
  have ef : deepQueryUseP.eval ⟪Γ,M,t,d⟫ = contextApplyP.eval ⟪Γ,⟪u,neg ℒₒᵣ a ^⋎ b⟫,d⟫ := by
    simp [deepQueryUseP,axQ,eR,Q,S,w,u,qqAll,axL,R,e]
  rw [ef]
  exact hh

private def dynArgs : Nat → Program
  | 0 => .arg
  | i+1 => .snd (dynArgs i)
private def atArg (i : Nat) : Program := .fst (dynArgs i)
private def applyDeep (Γ st argP : Program) : Program :=
  .call contextApplyP (.pair Γ (.pair st argP))

/-- Deepest original joint query: actual two range queries, projections
of the actual five-conjunct arithmetic lookup, and the predecessor proof.
Input ⟪Γ,W,Mp,Mq,p,q,r,prevState⟫. -/
def deepestJointP : Program :=
  let Γ := atArg 0
  let W := atArg 1
  let M := atArg 2
  let N := atArg 3
  let p := atArg 4
  let q := atArg 5
  let r := atArg 6
  let st := dynArgs 7
  let proof := fun path => Program.call (nativeJointProjectHypP path) (.pair Γ W)
  let rp := proof [false]
  let rq := proof [true,false]
  let j := proof [true,true,false]
  let sp := proof [true,true,true,false]
  let sq := proof [true,true,true,true]
  let uP := .fst (.call deepQueryUseP (.pair Γ (.pair M (.pair p rp))))
  let uQ := .fst (.call deepQueryUseP (.pair Γ (.pair N (.pair q rq))))
  let c := .call rankAndUseStateP (.pair st (.pair p (.pair q r)))
  applyDeep Γ (applyDeep Γ (applyDeep Γ (applyDeep Γ (applyDeep Γ c j) sp) sq) uP) uQ

theorem deepestJointP_primrec : Primrec (Native.run deepestJointP) := Native.run_primrec _

private theorem advance (Γ : V) (a b : FDeep V 0) (st d : V)
    (hΓ : IsFormulaSet ℒₒᵣ Γ)
    (hst : π₂ st = (a ➝ b).val)
    (hL : PA.Derivation (π₁ st))
    (hLs : fstIdx (π₁ st) ⊆ insert (a ➝ b).val Γ)
    (hR : PA.DerivationOf d (insert a.val Γ)) :
    let out := contextApplyP.eval ⟪Γ,st,d⟫
    π₂ out = b.val ∧ PA.DerivationOf (π₁ out) (insert b.val Γ) := by
  have e : (⟪π₁ st,(a ➝ b).val⟫ : V) = st := by rw [←hst]; exact pair_unpair _
  have hm := contextApplyP_checked a.isSemiformula_zero b.isSemiformula_zero hΓ hL hLs hR.2
    (by rw [hR.1])
  exact e ▸ hm

open private queryAnd_instance from PropSnd.NumeralRule.PositiveHistoryD2LookupLogic in
theorem deepestJointP_checked (i K : V) (m n p q r : TDeep V) (Γ d : V)
    (hΓ : IsFormulaSet ℒₒᵣ Γ)
    (hd : Proof 0 d (openRankAnd i K).val)
    (hM : neg ℒₒᵣ (∀' d3RangeQueryBody i K m : FDeep V 0).val ∈ Γ)
    (hN : neg ℒₒᵣ (∀' d3RangeQueryBody i K n : FDeep V 0).val ∈ Γ)
    (hW : neg ℒₒᵣ
      (d3RangeNative m p ⋏ d3RangeNative n q ⋏ openVectorAndGraph r p q ⋏
        openSentGuard p ⋏ openSentGuard q : FDeep V 0).val ∈ Γ) :
    let M := d3RangeQueryBody i K m
    let N := d3RangeQueryBody i K n
    let W := d3RangeNative m p ⋏ d3RangeNative n q ⋏ openVectorAndGraph r p q ⋏
        openSentGuard p ⋏ openSentGuard q
    let z := deepestJointP.eval ⟪Γ,W.val,M.val,N.val,p.val,q.val,r.val,⟪d,(openRankAnd i K).val⟫⟫
    π₂ z = (d3RankPred i K r).val ∧ PA.DerivationOf (π₁ z) (insert (d3RankPred i K r).val Γ) := by
  intro M N W
  let rp := d3RangeNative m p
  let rq := d3RangeNative n q
  let j := openVectorAndGraph r p q
  let sp := openSentGuard p
  let sq := openSentGuard q
  let ap := d3RankPred i K p
  let aq := d3RankPred i K q
  let ar := d3RankPred i K r
  let E4 := aq ➝ ar
  let E3 := ap ➝ E4
  let E2 := sq ➝ E3
  let E1 := sp ➝ E2
  let E0 := j ➝ E1
  let proj (path : List Bool) := (nativeJointProjectHypP path).eval ⟪Γ,W.val⟫
  have hW' : neg ℒₒᵣ W.val ∈ Γ := hW
  have well : IsFormula ℒₒᵣ W.val := W.isSemiformula_zero
  have nodes : W.val = rp.val ^⋏ rq.val ^⋏ j.val ^⋏ sp.val ^⋏ sq.val := rfl
  have ptr {a b q : V} {path : List Bool} (ha : IsFormula ℒₒᵣ a)
      (hb : IsFormula ℒₒᵣ b) (h : JointPath path b q) :
      JointPath (true::path) (a ^⋏ b) q := JointPath.right ha hb h
  have ptl {a b : V} (ha : IsFormula ℒₒᵣ a) (hb : IsFormula ℒₒᵣ b) :
      JointPath [false] (a ^⋏ b) a := JointPath.left ha hb (.root a)
  have hrp : PA.DerivationOf (proj [false]) (insert rp.val Γ) := by
    apply nativeJointProjectHypP_checked hΓ well hW'
    rw [nodes]
    exact ptl rp.isSemiformula_zero (by simp [rq.isSemiformula_zero,j.isSemiformula_zero,sp.isSemiformula_zero,sq.isSemiformula_zero])
  have hrq : PA.DerivationOf (proj [true,false]) (insert rq.val Γ) := by
    apply nativeJointProjectHypP_checked hΓ well hW'
    rw [nodes]
    exact ptr rp.isSemiformula_zero (by simp [rq.isSemiformula_zero,j.isSemiformula_zero,sp.isSemiformula_zero,sq.isSemiformula_zero])
      (ptl rq.isSemiformula_zero (by simp [j.isSemiformula_zero,sp.isSemiformula_zero,sq.isSemiformula_zero]))
  have hj : PA.DerivationOf (proj [true,true,false]) (insert j.val Γ) := by
    apply nativeJointProjectHypP_checked hΓ well hW'
    rw [nodes]
    exact ptr rp.isSemiformula_zero (by simp [rq.isSemiformula_zero,j.isSemiformula_zero,sp.isSemiformula_zero,sq.isSemiformula_zero])
      (ptr rq.isSemiformula_zero (by simp [j.isSemiformula_zero,sp.isSemiformula_zero,sq.isSemiformula_zero])
        (ptl j.isSemiformula_zero (by simp [sp.isSemiformula_zero,sq.isSemiformula_zero])))
  have hsp : PA.DerivationOf (proj [true,true,true,false]) (insert sp.val Γ) := by
    apply nativeJointProjectHypP_checked hΓ well hW'
    rw [nodes]
    exact ptr rp.isSemiformula_zero (by simp [rq.isSemiformula_zero,j.isSemiformula_zero,sp.isSemiformula_zero,sq.isSemiformula_zero])
      (ptr rq.isSemiformula_zero (by simp [j.isSemiformula_zero,sp.isSemiformula_zero,sq.isSemiformula_zero])
        (ptr j.isSemiformula_zero (by simp [sp.isSemiformula_zero,sq.isSemiformula_zero])
          (ptl sp.isSemiformula_zero sq.isSemiformula_zero)))
  have hsq : PA.DerivationOf (proj [true,true,true,true]) (insert sq.val Γ) := by
    apply nativeJointProjectHypP_checked hΓ well hW'
    rw [nodes]
    exact ptr rp.isSemiformula_zero (by simp [rq.isSemiformula_zero,j.isSemiformula_zero,sp.isSemiformula_zero,sq.isSemiformula_zero])
      (ptr rq.isSemiformula_zero (by simp [j.isSemiformula_zero,sp.isSemiformula_zero,sq.isSemiformula_zero])
        (ptr j.isSemiformula_zero (by simp [sp.isSemiformula_zero,sq.isSemiformula_zero])
          (ptr sp.isSemiformula_zero sq.isSemiformula_zero (.root _))))
  let aP := π₁ (deepQueryUseP.eval ⟪Γ,M.val,p.val,proj [false]⟫)
  let aQ := π₁ (deepQueryUseP.eval ⟪Γ,N.val,q.val,proj [true,false]⟫)
  have eP : substs1 ℒₒᵣ p.val M.val = neg ℒₒᵣ rp.val ^⋎ ap.val :=
    congrArg (fun f : FDeep V 0 => f.val) (queryAnd_instance i K m p)
  have eQ : substs1 ℒₒᵣ q.val N.val = neg ℒₒᵣ rq.val ^⋎ aq.val :=
    congrArg (fun f : FDeep V 0 => f.val) (queryAnd_instance i K n q)
  have haP : PA.DerivationOf aP (insert ap.val Γ) :=
    (deepQueryUseP_checked hΓ M.isSemiformula_one p.isSemiterm rp.isSemiformula_zero ap.isSemiformula_zero hM eP hrp).2
  have haQ : PA.DerivationOf aQ (insert aq.val Γ) :=
    (deepQueryUseP_checked hΓ N.isSemiformula_one q.isSemiterm rq.isSemiformula_zero aq.isSemiformula_zero hN eQ hrq).2
  let t0 := rankAndUseStateP.eval ⟪⟪d,(openRankAnd i K).val⟫,p.val,q.val,r.val⟫
  let t1 := contextApplyP.eval ⟪Γ,t0,proj [true,true,false]⟫
  let t2 := contextApplyP.eval ⟪Γ,t1,proj [true,true,true,false]⟫
  let t3 := contextApplyP.eval ⟪Γ,t2,proj [true,true,true,true]⟫
  let t4 := contextApplyP.eval ⟪Γ,t3,aP⟫
  have h0 := rankAndUseStateP_checked i K p q r hd
  change π₂ t0 = ((openRankAndBody i K).subst ![p,q,r]).val ∧ Proof 0 (π₁ t0) (π₂ t0) at h0
  rw [openRankAndBody_instance] at h0
  have e0 : π₂ t0 = E0.val := h0.1
  have hBase : PA.Proof (π₁ t0) E0.val := (proof_empty _ _).mp (e0 ▸ h0.2)
  have hsub : fstIdx (π₁ t0) ⊆ insert E0.val Γ := by
    rw [hBase.1]
    intro y hy
    simp only [mem_singleton_iff] at hy
    subst y
    simp
  have step1 := advance Γ j E1 t0 _ hΓ e0 hBase.2 hsub hj
  have step2 := advance Γ sp E2 t1 _ hΓ step1.1 step1.2.2 (by rw [step1.2.1]) hsp
  have step3 := advance Γ sq E3 t2 _ hΓ step2.1 step2.2.2 (by rw [step2.2.1]) hsq
  have step4 := advance Γ ap E4 t3 _ hΓ step3.1 step3.2.2 (by rw [step3.2.1]) haP
  have step5 := advance Γ aq ar t4 _ hΓ step4.1 step4.2.2 (by rw [step4.2.1]) haQ
  simpa only [deepestJointP,applyDeep,dynArgs,atArg,Program.eval_call,Program.eval_pair,
    Program.eval_fst,Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair,proj,aP,aQ,t0,t1,t2,t3,t4] using step5

end
end PropSnd.NumeralRule.NativeJointTerminal
