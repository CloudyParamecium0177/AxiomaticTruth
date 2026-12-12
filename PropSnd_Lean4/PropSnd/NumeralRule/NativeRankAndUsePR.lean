import PropSnd.NumeralRule.PositiveHistoryD2OpenZero
import PropSnd.NumeralRule.NativeProofTermSpecialize

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof PositiveHistory NativeProofTermSpecialize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev Tm (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :=
  Bootstrapping.Term V ℒₒᵣ
private theorem typed3 {K d : V} (m : F V 1) (t : Tm V)
    (hd : Proof K d (∀' m : F V 0).val) :
    let s := specializeTermState.eval ⟪⟪d,(∀' m : F V 0).val⟫,t.val⟫
    π₂ s = (m.subst ![t]).val ∧ Proof K (π₁ s) (π₂ s) := by
  simpa only [Bootstrapping.Semiformula.val_all] using
    (specializeTermState_checked m.isSemiformula_one t.isSemiterm hd)

/-- The actual predecessor conjunction proof is specialized at lower
range witnesses p,q and their actual joint result r. -/
def rankAndUseStateP : Program :=
  let st := Program.fst .arg
  let p := Program.fst (.snd .arg)
  let q := Program.fst (.snd (.snd .arg))
  let r := Program.snd (.snd (.snd .arg))
  let f := fun x y => Program.call specializeTermState (.pair x y)
  f (f (f st r) q) p

open private bShift_closed from PropSnd.NumeralRule.NativeOpenFormulaProgram in
attribute [local irreducible] specializeTermState in
theorem rankAndUseStateP_checked (i K : V) (p q r : Tm V) {d : V}
    (hd : Proof 0 d (openRankAnd i K).val) :
    let z := rankAndUseStateP.eval ⟪⟪d,(openRankAnd i K).val⟫,p.val,q.val,r.val⟫
    π₂ z = ((openRankAndBody i K).subst ![p,q,r]).val ∧ Proof 0 (π₁ z) (π₂ z) := by
  let B := openRankAndBody i K
  let m : F V 1 := ∀' ∀' B
  let v := Bootstrapping.SemitermVec.q (Bootstrapping.SemitermVec.q (![r] : Bootstrapping.SemitermVec V ℒₒᵣ 1 0))
  let B₂ : F V 2 := B.subst v
  let s := specializeTermState.eval ⟪⟪d,(∀' m : F V 0).val⟫,r.val⟫
  have e₂ : m.subst ![r] = ∀' ∀' B₂ := by simp [m,B₂,v]
  have h₂ := typed3 m r hd
  change π₂ s = _ ∧ Proof 0 (π₁ s) (π₂ s) at h₂
  rw [e₂] at h₂
  let B₁ : F V 1 := B₂.subst (Bootstrapping.SemitermVec.q (![q] : Bootstrapping.SemitermVec V ℒₒᵣ 1 0))
  have e₁ : (∀' B₂ : F V 1).subst ![q] = ∀' B₁ := by simp [B₁]
  have hs : (⟪π₁ s,(∀' ∀' B₂ : F V 0).val⟫ : V) = s := by rw [←h₂.1]; simp
  let t := specializeTermState.eval ⟪s,q.val⟫
  have h₁ := typed3 (∀' B₂) q (h₂.1 ▸ h₂.2)
  rw [e₁,hs] at h₁
  change π₂ t = (∀' B₁ : F V 0).val ∧ Proof 0 (π₁ t) (π₂ t) at h₁
  have ht : (⟪π₁ t,(∀' B₁ : F V 0).val⟫ : V) = t := by rw [←h₁.1]; simp
  have h₀ := typed3 B₁ p (h₁.1 ▸ h₁.2)
  rw [ht] at h₀
  have ep : B₁.subst ![p] = B.subst ![p,q,r] := by
    simp [B₁,B₂,v,Bootstrapping.Semiformula.substs_substs,Bootstrapping.SemitermVec.q,
      Matrix.vecHead,Matrix.vecTail,Fin.succ]
  rw [ep] at h₀
  simpa [rankAndUseStateP,t,s,m,B,openRankAnd] using h₀

end
end PropSnd.NumeralRule.NativeJointTerminal
