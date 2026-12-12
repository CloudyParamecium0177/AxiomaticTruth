import PropSnd.NumeralRule.NativeJointExClosePR
import PropSnd.NumeralRule.PositiveHistoryD2LookupLogic

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram PositiveHistory
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev FDeep (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (m : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ m
private def exCode (w : Program) : Program := .plus (.pair (.constant 7) w) .one
private def axC (S p : Program) : Program :=
  .plus (.pair (.ins p S) (.pair .zero p)) .one

/-- Actual close of the two lookup witnesses, using the literal two
eigencontexts. Input ⟪S,M,openedM,d_lookup,d_deep⟫. -/
def nativeJointLookupCloseP : Program :=
  let S := Program.fst .arg
  let M := Program.fst (.snd .arg)
  let Q := Program.fst (.snd (.snd .arg))
  let d := Program.fst (.snd (.snd (.snd .arg)))
  let e := Program.snd (.snd (.snd (.snd .arg)))
  let T := .ins (.call nativeNegProgram (exCode Q)) (.call shiftSetP S)
  let r := .call nativeJointExCloseP (.pair T (.pair Q (.pair (axC T (exCode Q)) e)))
  .call nativeJointExCloseP (.pair S (.pair (exCode M) (.pair d r)))

open private free_neg from PropSnd.NumeralRule.NativeEqualityTransportQuantPR

open private openAndRangeOuter_exact from PropSnd.NumeralRule.PositiveHistoryD2LookupLogic in
attribute [local irreducible] nativeJointExCloseP nativeNegProgram shiftSetP in
theorem nativeJointLookupCloseP_checked (S d e : V) (M : FDeep V 2)
    (hS : IsFormulaSet ℒₒᵣ S) (hd : PA.DerivationOf d (insert (∃' ∃' M : FDeep V 0).val S))
    (he : let Q := openAndRangeOuter M
          let T := insert (neg ℒₒᵣ (∃' Q : FDeep V 0).val) (setShift ℒₒᵣ S)
          PA.DerivationOf e (insert (neg ℒₒᵣ Q.free.val) (setShift ℒₒᵣ T))) :
    PA.DerivationOf (nativeJointLookupCloseP.eval ⟪S,M.val,(openAndRangeOuter M).val,d,e⟫) S := by
  let Q := openAndRangeOuter M
  let Q₁ : FDeep V 1 := ∃' M
  let QE : FDeep V 0 := ∃' Q
  let T := insert (neg ℒₒᵣ QE.val) (setShift ℒₒᵣ S)
  let w := axL (insert QE.val T) QE.val
  let r := nativeJointExCloseP.eval ⟪T,Q.val,w,e⟫
  have hf : free ℒₒᵣ Q₁.val = QE.val := congrArg (fun f : FDeep V 0 => f.val) (openAndRangeOuter_exact M)
  have eQ := free_neg Q.isSemiformula_one
  have eQ₁ := free_neg Q₁.isSemiformula_one
  have hQE := QE.isSemiformula_zero
  have hT : IsFormulaSet ℒₒᵣ T := by simp [T,hS,hQE]
  have hw : PA.DerivationOf w (insert QE.val T) :=
    ⟨by simp [w],Theory.Derivation.axL (by simp [hQE,hT]) (by simp) (by simp [T])⟩
  have he' : PA.DerivationOf e (insert (free ℒₒᵣ (neg ℒₒᵣ Q.val)) (setShift ℒₒᵣ T)) := by
    rw [eQ]
    exact he
  have hr : PA.DerivationOf r T := nativeJointExCloseP_checked hT Q.isSemiformula_one hw he'
  have hr' : PA.DerivationOf r (insert (free ℒₒᵣ (neg ℒₒᵣ Q₁.val)) (setShift ℒₒᵣ S)) := by
    rw [eQ₁,hf]
    exact hr
  have hZ := nativeJointExCloseP_checked hS Q₁.isSemiformula_one hd hr'
  have eN : nativeNegProgram.eval (⟪7,Q.val⟫+1) = neg ℒₒᵣ (⟪7,Q.val⟫+1) := nativeNegCode_exact hQE.isUFormula
  have eS : shiftSetP.eval S = setShift ℒₒᵣ S := shiftSetP_exact S hS
  have eZ : nativeJointLookupCloseP.eval ⟪S,M.val,Q.val,d,e⟫ =
      nativeJointExCloseP.eval ⟪S,Q₁.val,d,r⟫ := by
    simp [nativeJointLookupCloseP,exCode,axC,eN,eS,Q₁,QE,T,r,w,qqEx,axL]
  rw [eZ]
  exact hZ

end
end PropSnd.NumeralRule.NativeJointTerminal
