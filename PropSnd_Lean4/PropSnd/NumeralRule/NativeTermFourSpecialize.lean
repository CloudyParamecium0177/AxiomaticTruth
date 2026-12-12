import PropSnd.NumeralRule.NativeProofTermSpecialize

namespace PropSnd.NumeralRule.NativeProofTermSpecialize
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic NativeOpen FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : Nat) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev T (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ

/-- Input: ((proof, source), t₀,t₁,t₂,t₃). Quantifiers are discharged
outermost first, so t₃ is the first native instantiation. -/
def fourTermState : Program :=
  let s := Program.fst .arg
  let t₀ := Program.fst (.snd .arg)
  let t₁ := Program.fst (.snd (.snd .arg))
  let t₂ := Program.fst (.snd (.snd (.snd .arg)))
  let t₃ := Program.snd (.snd (.snd (.snd .arg)))
  let step := fun q t => Program.call specializeTermState (.pair q t)
  step (step (step (step s t₃) t₂) t₁) t₀

theorem fourTermState_primrec : Primrec (Native.run fourTermState) := Native.run_primrec _

private theorem typedState {K d : V} (m : F V 1) (t : T V)
    (hd : Proof K d (∀' m : F V 0).val) :
    let s := specializeTermState.eval ⟪⟪d,(∀' m : F V 0).val⟫,t.val⟫
    π₂ s = (m.subst ![t]).val ∧ Proof K (π₁ s) (π₂ s) := by
  simpa only [Bootstrapping.Semiformula.val_all] using
    (specializeTermState_checked m.isSemiformula_one (by simp) hd)

open private bShift_closed from PropSnd.NumeralRule.NativeOpenFormulaProgram in
set_option maxHeartbeats 1400000 in
theorem fourTermState_checked {K d : V} (m : F V 4) (t₀ t₁ t₂ t₃ : T V)
    (hd : Proof K d (∀' ∀' ∀' ∀' m : F V 0).val) :
    let s := fourTermState.eval ⟪⟪d,(∀' ∀' ∀' ∀' m : F V 0).val⟫,t₀.val,t₁.val,t₂.val,t₃.val⟫
    π₂ s = (m.subst ![t₀,t₁,t₂,t₃]).val ∧ Proof K (π₁ s) (π₂ s) := by
  let b₃ : F V 1 := ∀' ∀' ∀' m
  let m₂ : F V 3 := m.subst (Bootstrapping.SemitermVec.q
    (Bootstrapping.SemitermVec.q (Bootstrapping.SemitermVec.q (![t₃] : Bootstrapping.SemitermVec V ℒₒᵣ 1 0))))
  have e₃ : b₃.subst ![t₃] = ∀' ∀' ∀' m₂ := by simp [b₃,m₂]
  let r₃ := specializeTermState.eval ⟪⟪d,(∀' b₃ : F V 0).val⟫,t₃.val⟫
  have h₃ := typedState b₃ t₃ hd
  change π₂ r₃ = _ ∧ Proof K (π₁ r₃) (π₂ r₃) at h₃
  rw [e₃] at h₃
  let b₂ : F V 1 := ∀' ∀' m₂
  have h₃' : Proof K (π₁ r₃) (∀' b₂ : F V 0).val := h₃.1 ▸ h₃.2
  let m₁ : F V 2 := m₂.subst (Bootstrapping.SemitermVec.q
    (Bootstrapping.SemitermVec.q (![t₂] : Bootstrapping.SemitermVec V ℒₒᵣ 1 0)))
  have e₂ : b₂.subst ![t₂] = ∀' ∀' m₁ := by simp [b₂,m₁]
  let r₂ := specializeTermState.eval ⟪r₃,t₂.val⟫
  have er₃ : (⟪π₁ r₃,(∀' b₂ : F V 0).val⟫ : V) = r₃ := by rw [←h₃.1]; simp
  have h₂ := typedState b₂ t₂ h₃'
  rw [er₃] at h₂
  change π₂ r₂ = _ ∧ Proof K (π₁ r₂) (π₂ r₂) at h₂
  rw [e₂] at h₂
  let b₁ : F V 1 := ∀' m₁
  have h₂' : Proof K (π₁ r₂) (∀' b₁ : F V 0).val := h₂.1 ▸ h₂.2
  let m₀ : F V 1 := m₁.subst (Bootstrapping.SemitermVec.q (![t₁] : Bootstrapping.SemitermVec V ℒₒᵣ 1 0))
  have e₁ : b₁.subst ![t₁] = ∀' m₀ := by simp [b₁,m₀]
  let r₁ := specializeTermState.eval ⟪r₂,t₁.val⟫
  have er₂ : (⟪π₁ r₂,(∀' b₁ : F V 0).val⟫ : V) = r₂ := by rw [←h₂.1]; simp
  have h₁ := typedState b₁ t₁ h₂'
  rw [er₂] at h₁
  change π₂ r₁ = _ ∧ Proof K (π₁ r₁) (π₂ r₁) at h₁
  rw [e₁] at h₁
  have er₁ : (⟪π₁ r₁,(∀' m₀ : F V 0).val⟫ : V) = r₁ := by rw [←h₁.1]; simp
  have h₀ := typedState m₀ t₀ (h₁.1 ▸ h₁.2)
  rw [er₁] at h₀
  have ef : m₀.subst ![t₀] = m.subst ![t₀,t₁,t₂,t₃] := by
    simp [m₀,m₁,m₂,Bootstrapping.Semiformula.substs_substs,Bootstrapping.SemitermVec.q,
      Matrix.vecHead,Matrix.vecTail,Fin.succ]
    have B (t : T V) : termBShift ℒₒᵣ t.val = t.val := bShift_closed t.val (by simp)
    have S (t : T V) (w : V) : termSubst ℒₒᵣ w t.val = t.val :=
      termSubst_eq_self t.isSemiterm (by simp)
    have closed₂ (w : Bootstrapping.SemitermVec V ℒₒᵣ 2 1) :
        (Semiterm.subst ![t₀] (Semiterm.subst w t₂.bShift.bShift)) = t₂ := by
      apply Bootstrapping.Semiterm.ext
      simp [B,S]
    have closed₃ (w : Bootstrapping.SemitermVec V ℒₒᵣ 3 1) :
        (Semiterm.subst ![t₀] (Semiterm.subst w t₃.bShift.bShift.bShift)) = t₃ := by
      apply Bootstrapping.Semiterm.ext
      simp [B,S]
    rw [closed₂,closed₃]

  rw [ef] at h₀
  simpa [fourTermState,r₁,r₂,r₃,b₃] using h₀

end
end PropSnd.NumeralRule.NativeProofTermSpecialize
