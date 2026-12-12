import PropSnd.NumeralRule.NativeArithmeticCongruencePR
import PropSnd.NumeralRule.NativeContextMPPR

namespace PropSnd.NumeralRule.NativeArithmeticCongruencePR
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeContextMPPR
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne

private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : Nat) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev T (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ

def residual (k : Kind) (a b c d : T V) : F V 0 :=
  match k with
  | .add => a + c ≐ b + d
  | .mul => a * c ≐ b * d
  | .eq => (a ≐ c) ➝ (b ≐ d)
  | .ne => (a ≉ c) ➝ (b ≉ d)
  | .lt => (a <' c) ➝ (b <' d)
  | .nlt => (a ≮' c) ➝ (b ≮' d)

private theorem residualExact (k : Kind) (a b c d : T V) :
    instanceFormula k a b c d = ((a ≐ b) ➝ (c ≐ d) ➝ residual k a b c d) := rfl

/-- Input (h,a,b,c,d, left equality proof,right equality proof).
Native sequent equality proofs are used under the negative guard h;
the term case emits a congruence equality and the relation case its
remaining literal signed transport implication. -/
def useCongruenceP (k : Kind) : Program :=
  let h := Program.fst .arg
  let tail := Program.snd .arg
  let a := Program.fst tail
  let b := Program.fst (.snd tail)
  let c := Program.fst (.snd (.snd tail))
  let d := Program.fst (.snd (.snd (.snd tail)))
  let x := Program.fst (.snd (.snd (.snd (.snd tail))))
  let y := Program.snd (.snd (.snd (.snd (.snd tail))))
  let Γ := Program.ins h .zero
  let s₀ := Program.call (arithmeticCongruenceState k) (.pair a (.pair b (.pair c d)))
  let s₁ := Program.call contextApplyP (.pair Γ (.pair s₀ x))
  .call contextApplyP (.pair Γ (.pair s₁ y))

theorem useCongruenceP_primrec (k : Kind) : Primrec (Native.run (useCongruenceP k)) :=
  Native.run_primrec _

set_option maxHeartbeats 1800000 in
theorem useCongruenceP_checked (k : Kind) (h x y : V) (a b c d : T V)
    (hh : IsFormula ℒₒᵣ h)
    (hx : PA.DerivationOf x (insert (a ≐ b).val ({h}:V)))
    (hy : PA.DerivationOf y (insert (c ≐ d).val ({h}:V))) :
    let s := (useCongruenceP k).eval ⟪h,a.val,b.val,c.val,d.val,x,y⟫
    π₂ s = (residual k a b c d).val ∧
      PA.DerivationOf (π₁ s) (insert (π₂ s) ({h}:V)) := by
  let Γ : V := {h}
  let p := (a ≐ b).val
  let q := (c ≐ d).val
  let r := (residual k a b c d).val
  let U := neg ℒₒᵣ q ^⋎ r
  let W := neg ℒₒᵣ p ^⋎ U
  let s₀ := (arithmeticCongruenceState k).eval ⟪a.val,b.val,c.val,d.val⟫
  let s₁ := contextApplyP.eval ⟪Γ,s₀,x⟫
  have hΓ : IsFormulaSet ℒₒᵣ Γ := by simp [Γ,hh]
  have hp := (a ≐ b).isSemiformula_zero
  have hq := (c ≐ d).isSemiformula_zero
  have hr := (residual k a b c d).isSemiformula_zero
  have hU : IsFormula ℒₒᵣ U := (IsSemiformula.or (L:=ℒₒᵣ)).mpr ⟨hq.neg,hr⟩
  have G := arithmeticCongruenceState_checked k a b c d
  rw [residualExact] at G
  change π₂ s₀ = W ∧ Proof 0 (π₁ s₀) (π₂ s₀) at G
  have h₀ : PA.DerivationOf (π₁ s₀) ({W}:V) := by
    have H := (proof_empty _ _).mp G.2
    rw [G.1] at H
    exact H
  have hF₀ : (⟪π₁ s₀,W⟫ : V) = s₀ := by rw [←G.1]; simp
  have hS₀ : fstIdx (π₁ s₀) ⊆ insert W Γ := by
    rw [h₀.1]
    intro z hz
    have e : z = W := by simpa using hz
    simp [e]
  have hX : fstIdx x ⊆ insert p Γ := by rw [hx.1]
  have h1 := contextApplyP_checked hp hU hΓ h₀.2 hS₀ hx.2 hX
  change π₂ (contextApplyP.eval ⟪Γ,⟪π₁ s₀,W⟫,x⟫) = U ∧ _ at h1
  rw [hF₀] at h1
  change π₂ s₁ = U ∧ PA.DerivationOf (π₁ s₁) (insert U Γ) at h1
  have hF₁ : (⟪π₁ s₁,U⟫ : V) = s₁ := by rw [←h1.1]; simp
  have hS₁ : fstIdx (π₁ s₁) ⊆ insert U Γ := by rw [h1.2.1]
  have hY : fstIdx y ⊆ insert q Γ := by rw [hy.1]
  have h2 := contextApplyP_checked hq hr hΓ h1.2.2 hS₁ hy.2 hY
  change π₂ (contextApplyP.eval ⟪Γ,⟪π₁ s₁,U⟫,y⟫) = r ∧ _ at h2
  rw [hF₁] at h2
  have H : (useCongruenceP k).eval ⟪h,a.val,b.val,c.val,d.val,x,y⟫ =
      contextApplyP.eval ⟪Γ,s₁,y⟫ := by
    simp [useCongruenceP,Γ,s₀,s₁,singleton_eq_insert,emptyset_def]
  dsimp only
  rw [H]
  have hg := h2.2
  rw [h2.1]
  exact ⟨rfl,hg⟩

end
end PropSnd.NumeralRule.NativeArithmeticCongruencePR
