import PropSnd.NumeralRule.NativeCompileJointLookupPR
import PropSnd.NumeralRule.NativeJointLookupFromProofPR
import PropSnd.NumeralRule.NativeJointQueryClosePR
import PropSnd.NumeralRule.NativeInheritedQueryPR
import PropSnd.NumeralRule.NativeOpenRankMonoPR

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram PositiveHistory
  NativeFixedNormalize NativeOpenRankMono WitnessVectorBase NativeInheritedArithmetic
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
set_option maxHeartbeats 1700000
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev FJoint (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev TJoint (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :=
  Bootstrapping.Term V ℒₒᵣ
private def ys : Nat → Program
  | 0 => .arg
  | n+1 => .snd (ys n)
private def yf (n : Nat) : Program := .fst (ys n)
private def en (x : ℕ) : Program := .plus (.pair .one (.constant x)) .one

/-- Generate the entire joint universal query from the literal joint
payload and two range hypotheses, using only one actual predecessor proof. -/
def jointRangeQueryP : Program :=
  let S := yf 0
  let m := yf 1
  let n := yf 2
  let s := yf 3
  let W := yf 4
  let R := yf 5
  let A := yf 6
  let L := yf 7
  let Q := yf 8
  let QF := yf 9
  let M₃ := yf 10
  let N₃ := yf 11
  let st := ys 12
  let rf := .call freeP R
  let af := .call freeP A
  let T := .ins (.call nativeNegProgram rf) (.ins af (.call shiftSetP S))
  let dl := .fst (.call compileJointLookupP (.pair T (.pair (.call shiftTermP m)
    (.pair (.call shiftTermP n) (.pair (.call shiftTermP s) (.pair (en 0) (.pair (.call shiftFormulaP W) rf)))))))
  let dr := .call lookupFromProofP (.pair T (.pair L (.pair Q (.pair QF (.pair M₃
    (.pair N₃ (.pair (en 2) (.pair st dl))))))))
  .call nativeJointQueryCloseP (.pair S (.pair R (.pair A dr)))

theorem jointRangeQueryP_primrec : Primrec (Native.run jointRangeQueryP) := Native.run_primrec _

open private inheritedRangeAt_free from PropSnd.NumeralRule.NativeInheritedQueryPR
open private oneMatrix oneMatrix_closed from PropSnd.NumeralRule.WitnessTupleActualPrepend
open private quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof
attribute [local irreducible] nativeNegProgram shiftSetP shiftTermP shiftFormulaP freeP
  compileJointLookupP lookupFromProofP nativeJointQueryCloseP in
theorem jointRangeQueryP_checked (i K : V) (m n s : TJoint V) (X : FJoint V 0) (S d : V)
    (hS : IsFormulaSet ℒₒᵣ S)
    (hW : neg ℒₒᵣ (openVectorAndGraph s m n ⋏ openMatrixTest m ⋏ openMatrixTest n ⋏ X : FJoint V 0).val ∈ S)
    (hM : neg ℒₒᵣ (∀' d3RangeQueryBody i K m : FJoint V 0).val ∈ S)
    (hN : neg ℒₒᵣ (∀' d3RangeQueryBody i K n : FJoint V 0).val ∈ S)
    (hd : Proof 0 d (openRankAnd i K).val) :
    let W := openVectorAndGraph s m n ⋏ openMatrixTest m ⋏ openMatrixTest n ⋏ X
    let R := inheritedRangeAt s
    let A := rankMatrix vectorNamedProvability i K
    let u : TJoint V := Bootstrapping.Semiterm.fvar 0
    let L := openAndRangeBody m.shift n.shift u
    let Q := openAndRangeOuter L
    let M₃ := d3RangeQueryBody i K m.shift.shift.shift
    let N₃ := d3RangeQueryBody i K n.shift.shift.shift
    PA.DerivationOf (jointRangeQueryP.eval ⟪S,m.val,n.val,s.val,W.val,R.val,A.val,
      L.val,Q.val,Q.free.val,M₃.val,N₃.val,⟪d,(openRankAnd i K).val⟫⟫)
      (insert (∀' d3RangeQueryBody i K s : FJoint V 0).val S) := by
  intro W R A u L Q M₃ N₃
  have eR : R.free = d3RangeNative s.shift u := inheritedRangeAt_free s
  have eA : A.free = d3RankPred i K u := by
    simp [A,rankMatrix,d3RankPred,Bootstrapping.Semiformula.free,
      oneMatrix_closed (Internal.only_template vectorNamedProvability K i),u]
  have eW : W.shift = openVectorAndGraph s.shift m.shift n.shift ⋏
      openMatrixTest m.shift ⋏ openMatrixTest n.shift ⋏ X.shift := by
    simp [W,openVectorAndGraph_shift,openMatrixTest_shift]
  let T := insert (neg ℒₒᵣ R.free.val) (insert A.free.val (setShift ℒₒᵣ S))
  have hT : IsFormulaSet ℒₒᵣ T := by simp [T,hS]
  have lift (f : FJoint V 0) (h : f.val ∈ S) : f.shift.val ∈ T := by
    have e : shift ℒₒᵣ f.val ∈ setShift ℒₒᵣ S := (mem_setShift_iff (L:=ℒₒᵣ)).mpr ⟨_,h,rfl⟩
    simp [T,e]
  have hW' : neg ℒₒᵣ W.shift.val ∈ T := by
    have H := lift (∼W) hW
    simpa only [Bootstrapping.Semiformula.shift_neg] using H
  have hM' : neg ℒₒᵣ (∀' d3RangeQueryBody i K m.shift : FJoint V 0).val ∈ T := by
    have H := lift (∼(∀' d3RangeQueryBody i K m : FJoint V 0)) hM
    simpa only [Bootstrapping.Semiformula.shift_neg,Bootstrapping.Semiformula.shift_all,
      d3RangeQueryBody_shift] using H
  have hN' : neg ℒₒᵣ (∀' d3RangeQueryBody i K n.shift : FJoint V 0).val ∈ T := by
    have H := lift (∼(∀' d3RangeQueryBody i K n : FJoint V 0)) hN
    simpa only [Bootstrapping.Semiformula.shift_neg,Bootstrapping.Semiformula.shift_all,
      d3RangeQueryBody_shift] using H
  have hr : neg ℒₒᵣ (d3RangeNative s.shift u).val ∈ T := by rw [←eR]; simp [T]
  have ha : (d3RankPred i K u).val ∈ T := by rw [←eA]; simp [T]
  let dl := π₁ (compileJointLookupP.eval ⟪T,m.shift.val,n.shift.val,s.shift.val,u.val,W.shift.val,R.free.val⟫)
  have hL := (compileJointLookupP_checked m.shift n.shift s.shift u X.shift T
    hT (eW ▸ hW') hr).2
  rw [←eW,←eR] at hL
  have hdl : PA.DerivationOf dl (insert (openAndRangeLookup m.shift n.shift u).val T) := hL
  let e := lookupFromProofP.eval ⟪T,L.val,Q.val,Q.free.val,M₃.val,N₃.val,
    u.shift.shift.val,⟪d,(openRankAnd i K).val⟫,dl⟫
  have he : PA.DerivationOf e T :=
    lookupFromProofP_checked i K m.shift n.shift u T d dl hT ha hM' hN' hd hdl
  have hQ := nativeJointQueryCloseP_checked hS R.isSemiformula_one A.isSemiformula_one he
  have hBody : d3RangeQueryBody i K s = R ➝ A := rfl
  have hit : (insert (^∀ (neg ℒₒᵣ R.val ^⋎ A.val)) S : V) =
      insert (∀' d3RangeQueryBody i K s : FJoint V 0).val S := by rw [hBody]; rfl
  have enr : nativeNegProgram.eval (free ℒₒᵣ R.val) = neg ℒₒᵣ (free ℒₒᵣ R.val) := nativeNegCode_exact R.free.isSemiformula.isUFormula
  have fr : freeP.eval R.val = R.free.val := freeP_exact R.isSemiformula_one
  have fa : freeP.eval A.val = A.free.val := freeP_exact A.isSemiformula_one
  have eS : shiftSetP.eval S = setShift ℒₒᵣ S := shiftSetP_exact S hS
  have es (t : TJoint V) : shiftTermP.eval t.val = t.shift.val := shiftTermOut_exact t.val t.isSemiterm.isUTerm
  have ws : shiftFormulaP.eval W.val = W.shift.val := shiftFormulaOut_exact W.val W.isSemiformula.isUFormula
  have eu : (⟪1,2⟫+1:V) = u.shift.shift.val := by
    simp [u,qqFvar]
    norm_num
  have hcode : jointRangeQueryP.eval ⟪S,m.val,n.val,s.val,W.val,R.val,A.val,
      L.val,Q.val,Q.free.val,M₃.val,N₃.val,⟪d,(openRankAnd i K).val⟫⟫ =
      nativeJointQueryCloseP.eval ⟪S,R.val,A.val,e⟫ := by
    simp [jointRangeQueryP,yf,ys,en,fr,fa,enr,eS,es,ws,e,dl,T,eu,u,qqFvar]
  rw [hcode,←hit]
  exact hQ

end
end PropSnd.NumeralRule.NativeJointTerminal

