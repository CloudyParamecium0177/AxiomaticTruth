import PropSnd.NumeralRule.NativeJointFreshWitnessPR
import PropSnd.NumeralRule.NativeJointProjectHypPR
import PropSnd.NumeralRule.NativeJointQueryClosePR
import PropSnd.NumeralRule.PositiveHistoryD2LookupLogic

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeFixedNormalize PositiveHistory
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
set_option maxHeartbeats 1200000
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev FU (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev TU (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :=
  Bootstrapping.Term V ℒₒᵣ
private def gs : Nat → Program
  | 0 => .arg
  | n+1 => .snd (gs n)
private def gf (n : Nat) : Program := .fst (gs n)
private def cutP (S q l r : Program) : Program :=
  .plus (.pair S (.pair (.constant 8) (.pair q (.pair l r)))) .one

/-- Finish the fresh-fresh upper case after the actual joint query has
run. The temporary negative query assumptions are cut away via
projections from the original two witness payloads. -/
def finishJointAfterRangeP : Program :=
  let S := gf 0
  let W := gf 1
  let Wp := gf 2
  let Wq := gf 3
  let Qm := gf 4
  let Qn := gf 5
  let M := gf 6
  let s := gf 7
  let T := gf 8
  let Qs := gf 9
  let dQ := gs 10
  let S₁ := .ins (.call nativeNegProgram Qn) S
  let S₂ := .ins (.call nativeNegProgram Qm) S₁
  let term := .call (nativeJointProjectHypP [true,true,true]) (.pair S₂ W)
  let d := .call jointFreshWitnessP (.pair S₂ (.pair M (.pair s (.pair T (.pair Qs (.pair term dQ))))))
  let p := .call (nativeJointProjectHypP [true]) (.pair S₁ Wp)
  let q := .call (nativeJointProjectHypP [true]) (.pair S Wq)
  cutP S Qn q (cutP S₁ Qm p d)

attribute [local irreducible] nativeNegProgram nativeJointProjectHypP jointFreshWitnessP in
theorem finishJointAfterRangeP_checked (i K : V) (p q r m n s : TU V) (S dQ : V)
    (hS : IsFormulaSet ℒₒᵣ S)
    (hF : (d3FreshBranch i K r).val ∈ S)
    (hW : neg ℒₒᵣ (openVectorAndGraph s m n ⋏ openMatrixTest m ⋏ openMatrixTest n ⋏
        openTerminalAt (SNum K) r s : FU V 0).val ∈ S)
    (hWp : neg ℒₒᵣ (openTerminalAt (SNum K) p m ⋏
        (∀' d3RangeQueryBody i K m) : FU V 0).val ∈ S)
    (hWq : neg ℒₒᵣ (openTerminalAt (SNum K) q n ⋏
        (∀' d3RangeQueryBody i K n) : FU V 0).val ∈ S)
    (hQ : let Qm : FU V 0 := ∀' d3RangeQueryBody i K m
          let Qn : FU V 0 := ∀' d3RangeQueryBody i K n
          let Qs : FU V 0 := ∀' d3RangeQueryBody i K s
          PA.DerivationOf dQ (insert Qs.val (insert (neg ℒₒᵣ Qm.val) (insert (neg ℒₒᵣ Qn.val) S)))) :
    let T := openTerminalAt (SNum K) r s
    let Qm : FU V 0 := ∀' d3RangeQueryBody i K m
    let Qn : FU V 0 := ∀' d3RangeQueryBody i K n
    let Qs : FU V 0 := ∀' d3RangeQueryBody i K s
    let W := openVectorAndGraph s m n ⋏ openMatrixTest m ⋏ openMatrixTest n ⋏ T
    let Wp := openTerminalAt (SNum K) p m ⋏ Qm
    let Wq := openTerminalAt (SNum K) q n ⋏ Qn
    let M := d3FreshBody i K r
    PA.DerivationOf (finishJointAfterRangeP.eval
      ⟪S,W.val,Wp.val,Wq.val,Qm.val,Qn.val,M.val,s.val,T.val,Qs.val,dQ⟫) S := by
  intro T Qm Qn Qs W Wp Wq M
  let S₁ := insert (neg ℒₒᵣ Qn.val) S
  let S₂ := insert (neg ℒₒᵣ Qm.val) S₁
  let t := (nativeJointProjectHypP [true,true,true]).eval ⟪S₂,W.val⟫
  let d := jointFreshWitnessP.eval ⟪S₂,M.val,s.val,T.val,Qs.val,t,dQ⟫
  let dP := (nativeJointProjectHypP [true]).eval ⟪S₁,Wp.val⟫
  let dN := (nativeJointProjectHypP [true]).eval ⟪S,Wq.val⟫
  have hm := Qm.isSemiformula_zero
  have hn := Qn.isSemiformula_zero
  have hS₁ : IsFormulaSet ℒₒᵣ S₁ := by simp [S₁,hS]
  have hS₂ : IsFormulaSet ℒₒᵣ S₂ := by simp [S₂,hS₁]
  have hW₂ : neg ℒₒᵣ W.val ∈ S₂ := by change neg ℒₒᵣ W.val ∈ S at hW; simp [S₂,S₁,hW]
  have hWp₁ : neg ℒₒᵣ Wp.val ∈ S₁ := by change neg ℒₒᵣ Wp.val ∈ S at hWp; simp [S₁,hWp]
  have ht : PA.DerivationOf t (insert T.val S₂) := by
    let J := openVectorAndGraph s m n
    let P := openMatrixTest m
    let Q := openMatrixTest n
    have hJ := J.isSemiformula_zero
    have hP := P.isSemiformula_zero
    have hQv := Q.isSemiformula_zero
    have hT := T.isSemiformula_zero
    exact nativeJointProjectHypP_checked hS₂ W.isSemiformula_zero hW₂
      (JointPath.right hJ (by simp [hT])
        (JointPath.right hP (by simp [hT])
          (JointPath.right hQv hT (.root _))))
  have hF₂ : (d3FreshBranch i K r).val ∈ S₂ := by simp [S₂,S₁,hF]
  have hD : PA.DerivationOf d S₂ := jointFreshWitnessP_checked i K r s S₂ t dQ hS₂ hF₂ ht hQ
  have hP : PA.DerivationOf dP (insert Qm.val S₁) :=
    nativeJointProjectHypP_checked hS₁ Wp.isSemiformula_zero hWp₁
      (JointPath.right (openTerminalAt (SNum K) p m).isSemiformula_zero hm (.root _))
  have hN : PA.DerivationOf dN (insert Qn.val S) :=
    nativeJointProjectHypP_checked hS Wq.isSemiformula_zero hWq
      (JointPath.right (openTerminalAt (SNum K) q n).isSemiformula_zero hn (.root _))
  let d₁ := cutRule S₁ Qm.val dP d
  let d₂ := cutRule S Qn.val dN d₁
  have hd₁ : PA.DerivationOf d₁ S₁ := ⟨by simp [d₁],Theory.Derivation.cutRule hP hD⟩
  have hd₂ : PA.DerivationOf d₂ S := ⟨by simp [d₂],Theory.Derivation.cutRule hN hd₁⟩
  have em : nativeNegProgram.eval Qm.val = neg ℒₒᵣ Qm.val := nativeNegCode_exact hm.isUFormula
  have en : nativeNegProgram.eval Qn.val = neg ℒₒᵣ Qn.val := nativeNegCode_exact hn.isUFormula
  have e : finishJointAfterRangeP.eval ⟪S,W.val,Wp.val,Wq.val,Qm.val,Qn.val,M.val,s.val,T.val,Qs.val,dQ⟫ = d₂ := by
    simp [finishJointAfterRangeP,cutP,gs,gf,em,en,d₂,d₁,d,dP,dN,t,S₁,S₂,cutRule]
  rw [e]
  exact hd₂

end
end PropSnd.NumeralRule.NativeJointTerminal

