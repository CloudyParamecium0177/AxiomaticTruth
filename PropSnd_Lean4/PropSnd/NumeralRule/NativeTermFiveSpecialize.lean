import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.NativeTermFourSpecialize

namespace PropSnd.NumeralRule.NativeProofTermSpecialize
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic NativeOpen FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev T (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :=
  Bootstrapping.Term V ℒₒᵣ

/-- Input ⟪⟪d,∀⁵ B⟫,t0,t1,t2,t3,t4⟫. The five terms may contain
genuinely free names; none is reified by its numeric value. -/
def fiveTermState : Program :=
  let s := Program.fst .arg
  let t := Program.snd .arg
  let t₀ := Program.fst t
  let t₁ := Program.fst (.snd t)
  let t₂ := Program.fst (.snd (.snd t))
  let t₃ := Program.fst (.snd (.snd (.snd t)))
  let t₄ := Program.snd (.snd (.snd (.snd t)))
  let r := Program.call specializeTermState (.pair s t₄)
  .call fourTermState (.pair r (.pair t₀ (.pair t₁ (.pair t₂ t₃))))

theorem fiveTermState_primrec : Primrec (Native.run fiveTermState) := Native.run_primrec _

open private typedState from PropSnd.NumeralRule.NativeTermFourSpecialize
open private bShift_closed from PropSnd.NumeralRule.NativeOpenFormulaProgram

set_option maxHeartbeats 950000 in
attribute [local irreducible] specializeTermState fourTermState in
theorem fiveTermState_checked {K d : V} (B : F V 5) (t₀ t₁ t₂ t₃ t₄ : T V)
    (hd : Proof K d (∀' ∀' ∀' ∀' ∀' B : F V 0).val) :
    let s := fiveTermState.eval
      ⟪⟪d,(∀' ∀' ∀' ∀' ∀' B : F V 0).val⟫,t₀.val,t₁.val,t₂.val,t₃.val,t₄.val⟫
    π₂ s = (B.subst ![t₀,t₁,t₂,t₃,t₄]).val ∧ Proof K (π₁ s) (π₂ s) := by
  let m : F V 1 := ∀' ∀' ∀' ∀' B
  let u : Bootstrapping.SemitermVec V ℒₒᵣ 1 0 := ![t₄]
  let v := Bootstrapping.SemitermVec.q (Bootstrapping.SemitermVec.q
      (Bootstrapping.SemitermVec.q (Bootstrapping.SemitermVec.q u)))
  let A : F V 4 := B.subst v
  let r := specializeTermState.eval ⟪⟪d,(∀' m : F V 0).val⟫,t₄.val⟫
  have h₄ := typedState m t₄ hd
  change π₂ r = (m.subst ![t₄]).val ∧ Proof K (π₁ r) (π₂ r) at h₄
  have ea : m.subst ![t₄] = ∀' ∀' ∀' ∀' A := by simp [m,A,v,u]
  rw [ea] at h₄
  have hr : (⟪π₁ r,(∀' ∀' ∀' ∀' A : F V 0).val⟫ : V) = r := by rw [←h₄.1]; simp
  have h := fourTermState_checked A t₀ t₁ t₂ t₃ (h₄.1 ▸ h₄.2)
  rw [hr] at h
  have eA : A.subst ![t₀,t₁,t₂,t₃] = B.subst ![t₀,t₁,t₂,t₃,t₄] := by
    simp only [A,Bootstrapping.Semiformula.substs_substs]
    congr 1
    funext k
    fin_cases k
    · simp [v,u,Bootstrapping.SemitermVec.q]
    · simp [v,u,Bootstrapping.SemitermVec.q]
    · simp [v,u,Bootstrapping.SemitermVec.q]
    · simp [v,u,Bootstrapping.SemitermVec.q]
    · simp [v,u,Bootstrapping.SemitermVec.q]
      apply Bootstrapping.Semiterm.ext
      have et : termBShift ℒₒᵣ t₄.val = t₄.val := bShift_closed t₄.val t₄.isSemiterm
      simp [et,termSubst_eq_self t₄.isSemiterm (by simp)]
  rw [eA] at h
  simpa [fiveTermState,r,m] using h

end
end PropSnd.NumeralRule.NativeProofTermSpecialize
