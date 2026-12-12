import PropSnd.NumeralRule.NativeDeepestJointPR
import PropSnd.NumeralRule.NativeJointLookupClosePR

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram PositiveHistory
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
set_option maxHeartbeats 1400000
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev FLoc (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev TLoc (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :=
  Bootstrapping.Term V ℒₒᵣ
private def ss : Nat → Program
  | 0 => .arg
  | j+1 => .snd (ss j)
private def ff (j : Nat) : Program := .fst (ss j)
private def nodeFVar (x : ℕ) : Program := .plus (.pair .one (.constant x)) .one
private def qEx (p : Program) : Program := .plus (.pair (.constant 7) p) .one

/-- Open the actual pair of lower-range witnesses, use the previous
rank proof on their joint result, then close both native eigenvariables. -/
def lookupFromProofP : Program :=
  let S := ff 0
  let M := ff 1
  let Q := ff 2
  let W := ff 3
  let Mp := ff 4
  let Mq := ff 5
  let r := ff 6
  let st := ff 7
  let dl := ss 8
  let T := .ins (.call nativeNegProgram (qEx Q)) (.call shiftSetP S)
  let Γ := .ins (.call nativeNegProgram W) (.call shiftSetP T)
  let dr := .fst (.call deepestJointP
    (.pair Γ (.pair W (.pair Mp (.pair Mq (.pair (nodeFVar 1) (.pair (nodeFVar 0) (.pair r st))))))))
  .call nativeJointLookupCloseP (.pair S (.pair M (.pair Q (.pair dl dr))))

theorem lookupFromProofP_primrec : Primrec (Native.run lookupFromProofP) := Native.run_primrec _

open private openAndRangeBody_exact from PropSnd.NumeralRule.PositiveHistoryD2LookupLogic in
attribute [local irreducible] nativeNegProgram shiftSetP deepestJointP nativeJointLookupCloseP in
theorem lookupFromProofP_checked (i K : V) (m n u : TLoc V) (S d dl : V)
    (hS : IsFormulaSet ℒₒᵣ S)
    (hC : (d3RankPred i K u).val ∈ S)
    (hMp : neg ℒₒᵣ (∀' d3RangeQueryBody i K m : FLoc V 0).val ∈ S)
    (hMq : neg ℒₒᵣ (∀' d3RangeQueryBody i K n : FLoc V 0).val ∈ S)
    (hd : Proof 0 d (openRankAnd i K).val)
    (hL : PA.DerivationOf dl (insert (openAndRangeLookup m n u).val S)) :
    let M := openAndRangeBody m n u
    let Q := openAndRangeOuter M
    let W := Q.free
    let Mp := d3RangeQueryBody i K m.shift.shift
    let Mq := d3RangeQueryBody i K n.shift.shift
    let r := u.shift.shift
    PA.DerivationOf (lookupFromProofP.eval
      ⟪S,M.val,Q.val,W.val,Mp.val,Mq.val,r.val,⟪d,(openRankAnd i K).val⟫,dl⟫) S := by
  intro M Q W Mp Mq r
  let QE : FLoc V 0 := ∃' Q
  let T := insert (neg ℒₒᵣ QE.val) (setShift ℒₒᵣ S)
  let Γ := insert (neg ℒₒᵣ W.val) (setShift ℒₒᵣ T)
  have hQE := QE.isSemiformula_zero
  have hW := W.isSemiformula_zero
  have hT : IsFormulaSet ℒₒᵣ T := by simp [T,hS,hQE]
  have hΓ : IsFormulaSet ℒₒᵣ Γ := by simp [Γ,hW,hT]
  have lift (f : FLoc V 0) (h : f.val ∈ S) : f.shift.shift.val ∈ Γ := by
    have h₁ : f.shift.val ∈ setShift ℒₒᵣ S := (mem_setShift_iff (L:=ℒₒᵣ)).mpr ⟨_,h,rfl⟩
    have h₂ : f.shift.val ∈ T := by
      change shift ℒₒᵣ f.val ∈ setShift ℒₒᵣ S at h₁
      simp [T,h₁]
    have h₃ : f.shift.shift.val ∈ setShift ℒₒᵣ T := (mem_setShift_iff (L:=ℒₒᵣ)).mpr ⟨_,h₂,rfl⟩
    change shift ℒₒᵣ (shift ℒₒᵣ f.val) ∈ setShift ℒₒᵣ T at h₃
    simp [Γ,h₃]
  have hgmp : neg ℒₒᵣ (∀' Mp : FLoc V 0).val ∈ Γ := by
    have H := lift (∼(∀' d3RangeQueryBody i K m : FLoc V 0)) hMp
    simpa only [Bootstrapping.Semiformula.shift_neg,Bootstrapping.Semiformula.shift_all,
      d3RangeQueryBody_shift] using H
  have hgmq : neg ℒₒᵣ (∀' Mq : FLoc V 0).val ∈ Γ := by
    have H := lift (∼(∀' d3RangeQueryBody i K n : FLoc V 0)) hMq
    simpa only [Bootstrapping.Semiformula.shift_neg,Bootstrapping.Semiformula.shift_all,
      d3RangeQueryBody_shift] using H
  have hc : (d3RankPred i K r).val ∈ Γ := by
    have H := lift (d3RankPred i K u) hC
    simpa only [d3RankPred_shift] using H
  let p : TLoc V := Bootstrapping.Semiterm.fvar 1
  let q : TLoc V := Bootstrapping.Semiterm.fvar 0
  have eW : W = d3RangeNative m.shift.shift p ⋏ d3RangeNative n.shift.shift q ⋏
      openVectorAndGraph r p q ⋏ openSentGuard p ⋏ openSentGuard q :=
    openAndRangeBody_exact m n u
  have hw : neg ℒₒᵣ W.val ∈ Γ := by simp [Γ]
  have hW' : neg ℒₒᵣ
      (d3RangeNative m.shift.shift p ⋏ d3RangeNative n.shift.shift q ⋏ openVectorAndGraph r p q ⋏
        openSentGuard p ⋏ openSentGuard q : FLoc V 0).val ∈ Γ := by rw [←eW]; exact hw
  let e := deepestJointP.eval ⟪Γ,W.val,Mp.val,Mq.val,p.val,q.val,r.val,⟪d,(openRankAnd i K).val⟫⟫
  have H := (deepestJointP_checked i K m.shift.shift n.shift.shift p q r Γ d hΓ hd hgmp hgmq hW').2
  rw [←eW,insert_eq_self_of_mem hc] at H
  have hd' : PA.DerivationOf (π₁ e) Γ := H
  have HZ := nativeJointLookupCloseP_checked S dl (π₁ e) M hS hL hd'
  have eN : nativeNegProgram.eval (⟪7,Q.val⟫+1) = neg ℒₒᵣ (⟪7,Q.val⟫+1) := nativeNegCode_exact hQE.isUFormula
  have eW' : nativeNegProgram.eval W.val = neg ℒₒᵣ W.val := nativeNegCode_exact hW.isUFormula
  have eS : shiftSetP.eval S = setShift ℒₒᵣ S := shiftSetP_exact S hS
  have eT : shiftSetP.eval (insert (neg ℒₒᵣ (⟪7,Q.val⟫+1)) (setShift ℒₒᵣ S)) =
      setShift ℒₒᵣ T := shiftSetP_exact T hT
  have eZ : lookupFromProofP.eval ⟪S,M.val,Q.val,W.val,Mp.val,Mq.val,r.val,⟪d,(openRankAnd i K).val⟫,dl⟫ =
      nativeJointLookupCloseP.eval ⟪S,M.val,Q.val,dl,π₁ e⟫ := by
    simp [lookupFromProofP,ss,ff,nodeFVar,qEx,e,eN,eW',eS,eT,T,QE,Γ,p,q,qqEx,qqFvar]
  rw [eZ]
  exact HZ

end
end PropSnd.NumeralRule.NativeJointTerminal
