import PropSnd.NumeralRule.NativeInheritedRegroupPR
import PropSnd.NumeralRule.NativeInheritedPointPR
import PropSnd.NumeralRule.NativeUniversalHypIntroPR
import PropSnd.NumeralRule.PositiveHistoryOpenFreshProof

namespace PropSnd.NumeralRule.NativeInheritedArithmetic
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic NativeOpen NativeShiftProgram FinitePAProof
  NativeFixedNormalize PositiveHistory
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
private abbrev FQ (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev TQ (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ

private def andCode (a b : Program) : Program := .plus (.pair (.constant 4) (.pair a b)) .one
private def impCode (a b : Program) : Program :=
  .plus (.pair (.constant 5) (.pair (.call nativeNegProgram a) b)) .one

def inheritedRangeAt (p : TQ V) : FQ V 1 :=
  (⌜normalFormula Internal.inRange⌝ : FQ V 2).subst ![p.bShift,Bootstrapping.Semiterm.bvar 0]

open private openSentGuard_shift quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof

private theorem inheritedRangeAt_free (p : TQ V) :
    (inheritedRangeAt p).free =
      ((⌜normalFormula Internal.inRange⌝ : FQ V 2).subst ![p.shift,Bootstrapping.Semiterm.fvar 0]) := by
  simp [inheritedRangeAt,Bootstrapping.Semiformula.free,Bootstrapping.Semiformula.shift_substs,
    Bootstrapping.Semiformula.substs_substs,quote_shift_fixed]
  congr 1
  funext i
  fin_cases i
  · rw [← Bootstrapping.Semiterm.bShift_shift_comm p]
    simp
  · simp

/-- Input ⟪p,A,Sent(p),[u↦Range(p,u)]⟫. The last two coordinates are
literal syntax, and matched to those exact formulas in the checker theorem. -/
def inheritedQueryP : Program :=
  let p := .fst .arg
  let A := .fst (.snd .arg)
  let s := .fst (.snd (.snd .arg))
  let R := .snd (.snd (.snd .arg))
  let a := .call substs1P (.pair p A)
  let x := .plus (.pair .one .zero) .one
  let af := .call shiftFormulaP a
  let sf := .call shiftFormulaP s
  let rf := .call freeP R
  let bf := .call freeP A
  let d := .call inheritedPointP (.pair (.call shiftTermP p) (.pair x
    (.pair (andCode sf rf) (.pair (.call shiftFormulaP A) (.pair af bf)))))
  let e := .call inheritedRegroupP (.pair sf (.pair rf (.pair af (.pair bf d))))
  .call nativeAllWithHypP (.pair (andCode s a) (.pair (impCode R A) e))

theorem inheritedQueryP_primrec : Primrec (Native.run inheritedQueryP) :=
  Native.run_primrec _

attribute [local irreducible] inheritedPointP inheritedRegroupP nativeAllWithHypP
  freeP substs1P shiftTermP shiftFormulaP nativeNegProgram in
theorem inheritedQueryP_checked (p : TQ V) (A : FQ V 1) :
    let s := openSentGuard p
    let R := inheritedRangeAt p
    let a := A.subst ![p]
    Proof 0 (inheritedQueryP.eval ⟪p.val,A.val,s.val,R.val⟫)
      (((s ⋏ a) ➝ ∀' (R ➝ A)) : FQ V 0).val := by
  intro s R a
  let x : TQ V := Bootstrapping.Semiterm.fvar 0
  have eS : openSentGuard p.shift = s.shift := by
    exact openSentGuard_shift p |>.symm
  have eR := inheritedRangeAt_free p
  change R.free = _ at eR
  have ea : A.shift.subst ![p.shift] = a.shift := by
    exact (Bootstrapping.Semiformula.shift_substs ![p] A).symm
  have eb : A.shift.subst ![x] = A.free := rfl
  let d := inheritedPointP.eval
    ⟪p.shift.val,x.val,(s.shift ⋏ R.free).val,A.shift.val,a.shift.val,A.free.val⟫
  have hd := inheritedPointP_checked p.shift x A.shift
  dsimp only at hd
  rw [eS,←eR,ea,eb] at hd
  change (𝗣𝗔 : ArithmeticTheory).Proof d
    (neg ℒₒᵣ a.shift.val ^⋎ neg ℒₒᵣ (s.shift ⋏ R.free).val ^⋎ A.free.val) at hd
  let e := inheritedRegroupP.eval ⟪s.shift.val,R.free.val,a.shift.val,A.free.val,d⟫
  have he := inheritedRegroupP_checked s.shift.isSemiformula_zero R.free.isSemiformula_zero
    a.shift.isSemiformula_zero A.free.isSemiformula_zero ((proof_empty _ _).mpr hd)
  change Proof 0 e
    (neg ℒₒᵣ (s.shift.val ^⋏ a.shift.val) ^⋎ (neg ℒₒᵣ R.free.val ^⋎ A.free.val)) at he
  let H := s ⋏ a
  let M := R ➝ A
  have eH : H.shift.val = s.shift.val ^⋏ a.shift.val := by simp [H]
  have eM : M.free.val = neg ℒₒᵣ R.free.val ^⋎ A.free.val := by
    simp [M,Bootstrapping.Semiformula.free,Bootstrapping.Semiformula.shift_imp,
      Bootstrapping.Semiformula.substs_imp,Bootstrapping.imp]
  have h0 : Proof 0 e (neg ℒₒᵣ (shift ℒₒᵣ H.val) ^⋎ free ℒₒᵣ M.val) := by
    change Proof 0 e (neg ℒₒᵣ H.shift.val ^⋎ M.free.val)
    rw [eH,eM]
    exact he
  have hf := nativeAllWithHypP_ok H.isSemiformula_zero M.isSemiformula_one h0
  have esp : shiftTermP.eval p.val = p.shift.val := shiftTermOut_exact p.val p.isSemiterm.isUTerm
  have esa : shiftFormulaP.eval A.val = A.shift.val := shiftFormulaOut_exact A.val A.isSemiformula.isUFormula
  have ess : shiftFormulaP.eval s.val = s.shift.val := shiftFormulaOut_exact s.val s.isSemiformula.isUFormula
  have esa' : shiftFormulaP.eval a.val = a.shift.val := shiftFormulaOut_exact a.val a.isSemiformula.isUFormula
  have esub := substs1P_exact p.isSemiterm A.isSemiformula_one
  change substs1P.eval ⟪p.val,A.val⟫ = a.val at esub
  have efA : freeP.eval A.val = A.free.val := freeP_exact A.isSemiformula_one
  have efR : freeP.eval R.val = R.free.val := freeP_exact R.isSemiformula_one
  have enR : nativeNegProgram.eval R.val = neg ℒₒᵣ R.val := nativeNegCode_exact R.isSemiformula.isUFormula
  have ecode : inheritedQueryP.eval ⟪p.val,A.val,s.val,R.val⟫ =
      nativeAllWithHypP.eval ⟪H.val,M.val,e⟫ := by
    simp [inheritedQueryP,andCode,impCode,H,M,e,d,esub,esp,esa,ess,esa',efA,efR,enR,x,qqAnd,qqOr,qqFvar,Bootstrapping.imp]
  rw [ecode]
  exact hf

end
end PropSnd.NumeralRule.NativeInheritedArithmetic
