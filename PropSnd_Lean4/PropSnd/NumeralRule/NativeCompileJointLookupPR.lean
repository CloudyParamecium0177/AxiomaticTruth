import PropSnd.NumeralRule.NativeJointRangeLookupPR
import PropSnd.NumeralRule.NativeJointProjectHypPR
import PropSnd.NumeralRule.NativeContextMPPR

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeContextMPPR PositiveHistory
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
set_option maxHeartbeats 950000
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev FLook (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev TLook (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :=
  Bootstrapping.Term V ℒₒᵣ
private def ds : Nat → Program
  | 0 => .arg
  | n+1 => .snd (ds n)
private def df (n : Nat) : Program := .fst (ds n)
private def appl (Γ st argP : Program) : Program :=
  .call contextApplyP (.pair Γ (.pair st argP))
private def initial (Γ p : Program) : Program :=
  .plus (.pair (.ins p Γ) (.pair .zero p)) .one

/-- Get the actual two-witness range lookup inside the successor context.
Input ⟪Γ,m,n,s,u,W,range⟫; W is the actual four-conjunct joint payload. -/
def compileJointLookupP : Program :=
  let Γ := df 0
  let m := df 1
  let n := df 2
  let s := df 3
  let u := df 4
  let W := df 5
  let R := ds 6
  let proj := fun path => Program.call (nativeJointProjectHypP path) (.pair Γ W)
  let st := .call andRangeLookupStateP (.pair u (.pair s (.pair n m)))
  appl Γ (appl Γ (appl Γ (appl Γ st (proj [false])) (proj [true,false]))
    (proj [true,true,false])) (initial Γ R)

private theorem move (Γ : V) (a b : FLook V 0) (st d : V)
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

attribute [local irreducible] andRangeLookupStateP contextApplyP in
theorem compileJointLookupP_checked (m n s u : TLook V) (X : FLook V 0) (Γ : V)
    (hΓ : IsFormulaSet ℒₒᵣ Γ)
    (hW : neg ℒₒᵣ (openVectorAndGraph s m n ⋏ openMatrixTest m ⋏ openMatrixTest n ⋏ X : FLook V 0).val ∈ Γ)
    (hR : neg ℒₒᵣ (d3RangeNative s u).val ∈ Γ) :
    let W := openVectorAndGraph s m n ⋏ openMatrixTest m ⋏ openMatrixTest n ⋏ X
    let z := compileJointLookupP.eval ⟪Γ,m.val,n.val,s.val,u.val,W.val,(d3RangeNative s u).val⟫
    π₂ z = (openAndRangeLookup m n u).val ∧
      PA.DerivationOf (π₁ z) (insert (openAndRangeLookup m n u).val Γ) := by
  intro W
  let J := openVectorAndGraph s m n
  let M := openMatrixTest m
  let N := openMatrixTest n
  let R := d3RangeNative s u
  let L := openAndRangeLookup m n u
  let A3 := R ➝ L
  let A2 := N ➝ A3
  let A1 := M ➝ A2
  let A0 := J ➝ A1
  let proj (path : List Bool) := (nativeJointProjectHypP path).eval ⟪Γ,W.val⟫
  have hJ : PA.DerivationOf (proj [false]) (insert J.val Γ) := by
    apply nativeJointProjectHypP_checked hΓ W.isSemiformula_zero hW
    exact JointPath.left J.isSemiformula_zero
      (by simp [X.isSemiformula_zero]) (.root _)
  have hM : PA.DerivationOf (proj [true,false]) (insert M.val Γ) := by
    apply nativeJointProjectHypP_checked hΓ W.isSemiformula_zero hW
    exact JointPath.right J.isSemiformula_zero
      (by simp [X.isSemiformula_zero])
      (JointPath.left M.isSemiformula_zero (by simp [X.isSemiformula_zero]) (.root _))
  have hN : PA.DerivationOf (proj [true,true,false]) (insert N.val Γ) := by
    apply nativeJointProjectHypP_checked hΓ W.isSemiformula_zero hW
    exact JointPath.right J.isSemiformula_zero
      (by simp [X.isSemiformula_zero])
      (JointPath.right M.isSemiformula_zero (by simp [X.isSemiformula_zero])
        (JointPath.left N.isSemiformula_zero X.isSemiformula_zero (.root _)))
  let a := axL (insert R.val Γ) R.val
  have hR' : PA.DerivationOf a (insert R.val Γ) :=
    ⟨by simp [a],Theory.Derivation.axL (by simp [hΓ,R.isSemiformula_zero]) (by simp) (by simp [hR,R])⟩
  let t0 := andRangeLookupStateP.eval ⟪u.val,s.val,n.val,m.val⟫
  let t1 := contextApplyP.eval ⟪Γ,t0,proj [false]⟫
  let t2 := contextApplyP.eval ⟪Γ,t1,proj [true,false]⟫
  let t3 := contextApplyP.eval ⟪Γ,t2,proj [true,true,false]⟫
  have h0 := andRangeLookupStateP_checked m n s u
  change π₂ t0 = A0.val ∧ Proof 0 (π₁ t0) (π₂ t0) at h0
  have hP : PA.Proof (π₁ t0) A0.val := (proof_empty _ _).mp (h0.1 ▸ h0.2)
  have hsub : fstIdx (π₁ t0) ⊆ insert A0.val Γ := by
    rw [hP.1]
    intro y hy
    simp only [mem_singleton_iff] at hy
    subst y
    simp
  have step1 := move Γ J A1 t0 _ hΓ h0.1 hP.2 hsub hJ
  have step2 := move Γ M A2 t1 _ hΓ step1.1 step1.2.2 (by rw [step1.2.1]) hM
  have step3 := move Γ N A3 t2 _ hΓ step2.1 step2.2.2 (by rw [step2.2.1]) hN
  have step4 := move Γ R L t3 _ hΓ step3.1 step3.2.2 (by rw [step3.2.1]) hR'
  simpa [compileJointLookupP,appl,initial,ds,df,proj,a,R,t0,t1,t2,t3,axL] using step4

end
end PropSnd.NumeralRule.NativeJointTerminal
