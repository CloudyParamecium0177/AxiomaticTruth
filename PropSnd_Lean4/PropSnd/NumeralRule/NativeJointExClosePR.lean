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
private def nodeE (s : Program) (tag : Nat) (u : Program) : Program :=
  .plus (.pair s (.pair (.constant tag) u)) .one

/-- The actual three existential closes in the joint rank step use
this cut with the literal fresh eigencontext. -/
def nativeJointExCloseP : Program :=
  let S := Program.fst .arg
  let M := Program.fst (.snd .arg)
  let dl := Program.fst (.snd (.snd .arg))
  let dr := Program.snd (.snd (.snd .arg))
  let E := Program.plus (.pair (.constant 7) M) .one
  let nM := .call nativeNegProgram M
  let nE := .plus (.pair (.constant 6) nM) .one
  let W := .ins nE S
  let U := .ins (.call freeP nM) (.call shiftSetP W)
  let e := nodeE W 4 (.pair nM (nodeE U 6 dr))
  nodeE S 8 (.pair E (.pair dl e))

theorem nativeJointExCloseP_primrec : Primrec (Native.run nativeJointExCloseP) := Native.run_primrec _

attribute [local irreducible] freeP shiftSetP nativeNegProgram in
theorem nativeJointExCloseP_checked {S M dl dr : V}
    (hS : IsFormulaSet ℒₒᵣ S) (hM : IsSemiformula ℒₒᵣ 1 M)
    (hL : PA.DerivationOf dl (insert (^∃ M) S))
    (hR : PA.DerivationOf dr (insert (free ℒₒᵣ (neg ℒₒᵣ M)) (setShift ℒₒᵣ S))) :
    PA.DerivationOf (nativeJointExCloseP.eval ⟪S,M,dl,dr⟫) S := by
  let E := ^∃ M
  let nM := neg ℒₒᵣ M
  let nE := ^∀ nM
  let W := insert nE S
  let U := insert (free ℒₒᵣ nM) (setShift ℒₒᵣ W)
  have vnM : IsSemiformula ℒₒᵣ 1 nM := hM.neg
  have vnE : IsFormula ℒₒᵣ nE := by simp [nE,vnM]
  have hW : IsFormulaSet ℒₒᵣ W := by simp [W,vnE,hS]
  have hU : IsFormulaSet ℒₒᵣ U := by simp [U,vnM,hW]
  have hsub : fstIdx dr ⊆ U := by
    rw [hR.1]
    intro x hx
    simp [U,W,nM] at hx ⊢
    tauto
  let w := wkRule U dr
  have hw : PA.DerivationOf w U :=
    ⟨by simp [w],Theory.Derivation.wkRule hU hsub ⟨rfl,hR.2⟩⟩
  let r := allIntro W nM w
  have hr : PA.DerivationOf r W := ⟨by simp [r],Theory.Derivation.allIntro (by simp [W,nE]) hw⟩
  have en : neg ℒₒᵣ E = nE := neg_ex hM.isUFormula
  have hr' : PA.DerivationOf r (insert (neg ℒₒᵣ E) S) := by rw [en]; exact hr
  have enM : nativeNegProgram.eval M = nM := nativeNegCode_exact hM.isUFormula
  have ef : freeP.eval nM = free ℒₒᵣ nM := freeP_exact vnM
  have es : shiftSetP.eval (insert (⟪6,nM⟫+1) S) = setShift ℒₒᵣ (insert (⟪6,nM⟫+1) S) := shiftSetP_exact W hW
  have e : nativeJointExCloseP.eval ⟪S,M,dl,dr⟫ = cutRule S E dl r := by
    simp [nativeJointExCloseP,nodeE,enM,ef,es,E,nE,W,U,w,r,qqEx,qqAll,allIntro,wkRule,cutRule]
  rw [e]
  exact ⟨by simp,Theory.Derivation.cutRule hL hr'⟩

end
end PropSnd.NumeralRule.NativeJointTerminal
