import PropSnd.NumeralRule.NativeEqualityTransportQuantPR

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private def nodeU (s : Program) (tag : Nat) (u : Program) : Program :=
  .plus (.pair s (.pair (.constant tag) u)) .one

/-- Introduce the original universal range query from the exact shifted
arithmetic range instance and actual lower-rank conclusion. -/
def nativeJointQueryCloseP : Program :=
  let S := Program.fst .arg
  let R := Program.fst (.snd .arg)
  let A := Program.fst (.snd (.snd .arg))
  let d := Program.snd (.snd (.snd .arg))
  let B := .plus (.pair (.constant 5) (.pair (.call nativeNegProgram R) A)) .one
  let U := .plus (.pair (.constant 6) B) .one
  let S' := .ins U S
  let a := .call freeP A
  let nr := .call nativeNegProgram (.call freeP R)
  let J := .ins (.call freeP B) (.call shiftSetP S')
  let W := .ins nr (.ins a J)
  let r := nodeU J 3 (.pair nr (.pair a (nodeU W 6 d)))
  nodeU S' 4 (.pair B r)

theorem nativeJointQueryCloseP_primrec : Primrec (Native.run nativeJointQueryCloseP) := Native.run_primrec _

open private free_neg from PropSnd.NumeralRule.NativeEqualityTransportQuantPR in
attribute [local irreducible] nativeNegProgram freeP shiftSetP in
theorem nativeJointQueryCloseP_checked {S R A d : V}
    (hS : IsFormulaSet ℒₒᵣ S) (hR : IsSemiformula ℒₒᵣ 1 R)
    (hA : IsSemiformula ℒₒᵣ 1 A)
    (hd : PA.DerivationOf d
      (insert (neg ℒₒᵣ (free ℒₒᵣ R)) (insert (free ℒₒᵣ A) (setShift ℒₒᵣ S)))) :
    PA.DerivationOf (nativeJointQueryCloseP.eval ⟪S,R,A,d⟫)
      (insert (^∀ (neg ℒₒᵣ R ^⋎ A)) S) := by
  let B := neg ℒₒᵣ R ^⋎ A
  let U := ^∀ B
  let S' := insert U S
  let a := free ℒₒᵣ A
  let nr := neg ℒₒᵣ (free ℒₒᵣ R)
  let J := insert (free ℒₒᵣ B) (setShift ℒₒᵣ S')
  let W := insert nr (insert a J)
  let w := wkRule W d
  let r := orIntro J nr a w
  have hB : IsSemiformula ℒₒᵣ 1 B := by simp [B,hR,hA]
  have hU : IsFormula ℒₒᵣ U := by simp [U,hB]
  have hS' : IsFormulaSet ℒₒᵣ S' := by simp [S',hU,hS]
  have hJ : IsFormulaSet ℒₒᵣ J := by simp [J,hB,hS']
  have hW : IsFormulaSet ℒₒᵣ W := by simp [W,nr,a,hR,hA,hJ]
  have ef : free ℒₒᵣ B = nr ^⋎ a := by
    calc
      free ℒₒᵣ B = free ℒₒᵣ (neg ℒₒᵣ R) ^⋎ free ℒₒᵣ A := by
        unfold B free substs1
        rw [shift_or hR.neg.isUFormula hA.isUFormula,
          substs_or hR.neg.shift.isUFormula hA.shift.isUFormula]
      _ = nr ^⋎ a := by rw [free_neg hR]
  have hs : fstIdx d ⊆ W := by
    rw [hd.1]
    intro x hx
    simp [W,J,S',nr,a] at hx ⊢
    tauto
  have hw : PA.DerivationOf w W := ⟨by simp [w],Theory.Derivation.wkRule hW hs ⟨rfl,hd.2⟩⟩
  have hr : PA.DerivationOf r J := ⟨by simp [r],Theory.Derivation.orIntro (by simp [J,←ef]) hw⟩
  have hf : PA.DerivationOf (allIntro S' B r) S' :=
    ⟨by simp,Theory.Derivation.allIntro (by simp [S',U]) hr⟩
  have eR : nativeNegProgram.eval R = neg ℒₒᵣ R := nativeNegCode_exact hR.isUFormula
  have eFR : freeP.eval R = free ℒₒᵣ R := freeP_exact hR
  have eFA : freeP.eval A = free ℒₒᵣ A := freeP_exact hA
  have eB : freeP.eval (⟪5,⟪neg ℒₒᵣ R,A⟫⟫+1) = free ℒₒᵣ B := freeP_exact hB
  have eN : nativeNegProgram.eval (free ℒₒᵣ R) = nr := nativeNegCode_exact hR.free.isUFormula
  have eS : shiftSetP.eval (insert (⟪6,⟪5,⟪neg ℒₒᵣ R,A⟫⟫+1⟫+1) S) =
      setShift ℒₒᵣ S' := shiftSetP_exact S' hS'
  have e : nativeJointQueryCloseP.eval ⟪S,R,A,d⟫ = allIntro S' B r := by
    simp [nativeJointQueryCloseP,nodeU,eR,eFR,eFA,eB,eN,eS,B,U,S',J,W,w,r,nr,a,
      qqOr,qqAll,wkRule,orIntro,allIntro]
  rw [e]
  exact hf

end
end PropSnd.NumeralRule.NativeJointTerminal
