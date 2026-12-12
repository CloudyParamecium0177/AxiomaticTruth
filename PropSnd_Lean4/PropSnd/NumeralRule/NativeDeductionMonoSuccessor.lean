-- Primitive-recursive successor constructor for append monotonicity of the original rank formula.
import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.NativeDeductionTerminalSeed
import PropSnd.NumeralRule.NativeDeductionRangeMonotone
import PropSnd.NumeralRule.NativeDeductionMonoShape
import PropSnd.NumeralRule.NativeDeductionMonoSpecialize

namespace PropSnd.NumeralRule.NativeDeductionMonoSuccessor
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeFixedNormalize NativeOpen NativeShiftProgram
open NativeDeductionRangeMonotone NativeDeductionMonoShape NativeDeductionMonoSpecialize
open NativeOpenRankMono NativeDeductionTerminalSeed
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4500
set_option maxHeartbeats 1500000

private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
local notation "BN" => NativeFixedNormalize.SNum
open private C evalImpUse shP openP negP from PropSnd.NumeralRule.NativeDeductionRangeMonotone
private abbrev Base := WitnessVectorBase.vectorNamedProvability

open PositiveHistory
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport
private abbrev NT : Semisentence ℒₒᵣ 3 :=
  normalFormula (Internal.terminal WitnessVectorBase.vectorNamedProvability)

def liveTerminal (K : V) : F V 2 :=
  (⌜NT⌝ : F V 3).subst ![(BN K).bShift.bShift,#'1,#'0]

theorem monoTerminalTarget_shape (K v : V) :
    monoTerminalTarget K v = ∀' ∀' (liveTerminal K ➝ liveTerminal (concat K v)) := by
  let ts : Bootstrapping.SemitermVec V ℒₒᵣ 3 0 :=
    ![BN (concat K v),BN v,
      BN K]
  let t : Bootstrapping.SemitermVec V ℒₒᵣ 5 2 := ts.q.q
  have eP : ((Bootstrapping.Semiterm.subst t)⨟ fun j => (⌜(![(#4 : ClosedSemiterm ℒₒᵣ 5),#1,#0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 5)) = ![(BN K).bShift.bShift,#'1,#'0] := by
    funext j; fin_cases j <;> simp [t,ts,Bootstrapping.SemitermVec.q]
  have eQ : ((Bootstrapping.Semiterm.subst t)⨟ fun j => (⌜(![(#2 : ClosedSemiterm ℒₒᵣ 5),#1,#0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 5)) = ![(BN (concat K v)).bShift.bShift,#'1,#'0] := by
    funext j; fin_cases j <;> simp [t,ts,Bootstrapping.SemitermVec.q]
  have H : (⌜monoTerminalCore⌝ : F V 3) = ∀' ∀'
     (⌜(“!NT #4 #1 #0 → !NT #2 #1 #0” : Semisentence ℒₒᵣ 5)⌝ : F V 5) := by
    apply Bootstrapping.Semiformula.ext
    simp [monoTerminalCore]
  simp only [monoTerminalTarget,H,Bootstrapping.Semiformula.substs_all]
  change (∀' ∀' ((⌜(“!NT #4 #1 #0 → !NT #2 #1 #0” : Semisentence ℒₒᵣ 5)⌝ : F V 5).subst t)) = _
  simp only [liveTerminal,LCWQIsoGödelQuote.imply,quoteSubst,Bootstrapping.Semiformula.substs_imp,
    Bootstrapping.Semiformula.substs_substs,eP,eQ]

private theorem liveTerminal_subst (K : V) (w m : Bootstrapping.Term V ℒₒᵣ) :
    (liveTerminal K).subst ![m,w] = openTerminalAt (BN K) w m := by
  simp only [liveTerminal,openTerminalAt,Bootstrapping.Semiformula.substs_substs]
  congr 1
  funext i
  fin_cases i <;> simp
  change (BN K).bShift.bShift.subst
      (![m,w] : Bootstrapping.SemitermVec V ℒₒᵣ 2 0) = BN K
  rw [Bootstrapping.Semiterm.bShift_substs_succ (L:=ℒₒᵣ)]
  change (BN K).bShift.subst (![w] : Bootstrapping.SemitermVec V ℒₒᵣ 1 0) = BN K
  exact Bootstrapping.Semiterm.bShift_substs_sing _ _




private def unpack (p : Program) := Program.snd (.minus p .one)
private def fstConn (p : Program) := Program.fst (unpack p)
private def sndConn (p : Program) := Program.snd (unpack p)
private def free0 : Program := .plus (.pair .one .zero) .one
private def free1 : Program := .plus (.pair .one .one) .one

def terminalEigenP : Program :=
  let g := Program.fst .arg
  let kv := Program.snd .arg
  let s := Program.call monoTerminalStateP kv
  let b := Program.call specializeTwoP (.pair s (.pair free1 free0))
  let nT := fstConn (.snd b)
  let U := sndConn (.snd b)
  let T := Program.call FinitePAProof.nativeNegProgram nT
  let S := Program.ins g (.ins nT (.ins U .zero))
  Program.call evalImpUse (.pair S (.pair T (.pair U (.fst b))))

private def fstConnEval (p : V) := π₁ (π₂ (p-1))
private def sndConnEval (p : V) := π₂ (π₂ (p-1))
attribute [local irreducible] monoTerminalStateP specializeTwoP nativeNegProgram in
theorem terminalEigenP_checked (g K v : V) (hg : IsFormula ℒₒᵣ g) :
    let T := (freshTerminal K).free.val
    let U := (freshTerminal (concat K v)).free.val
    PA.DerivationOf (terminalEigenP.eval ⟪g,K,v⟫) (C g (neg ℒₒᵣ T) U) := by
  let T := (freshTerminal K).free
  let U := (freshTerminal (concat K v)).free
  let w : Bootstrapping.Term V ℒₒᵣ := Bootstrapping.Semiterm.fvar 1
  let m : Bootstrapping.Term V ℒₒᵣ := Bootstrapping.Semiterm.fvar 0
  let b : F V 2 := liveTerminal K ➝ liveTerminal (concat K v)
  let s := monoTerminalStateP.eval ⟪K,v⟫
  let d := π₁ s
  have e : π₂ s = (∀' ∀' b : F V 0).val := by
    have h := (monoTerminalStateP_checked K v).2
    rw [monoTerminalTarget_shape] at h
    exact h
  have eq : s = ⟪d,(∀' ∀' b : F V 0).val⟫ :=
    (pair_unpair s).symm.trans (congrArg (fun t => ⟪d,t⟫) e)
  have hproof : Proof 0 d (∀' ∀' b : F V 0).val :=
    e ▸ (monoTerminalStateP_checked K v).1
  let out := specializeTwoP.eval ⟪s,w.val,m.val⟫
  have ho : π₂ out = (T ➝ U).val ∧ Proof 0 (π₁ out) (π₂ out) := by
    have h := specializeTwoP_exact d b w m hproof
    have hb : b.subst ![m,w] = (T ➝ U) := by
      simp only [b,Bootstrapping.Semiformula.substs_imp,liveTerminal_subst,T,U,freshTerminal_open,w,m]
    rw [hb] at h
    simpa only [out,eq] using h
  have hT : IsFormula ℒₒᵣ T.val := T.isSemiformula
  have hU : IsFormula ℒₒᵣ U.val := U.isSemiformula
  let S := C g (neg ℒₒᵣ T.val) U.val
  have hS : IsFormulaSet ℒₒᵣ S := by simp [S,C,hg,hT,hU]
  have hx : π₂ out = neg ℒₒᵣ T.val ^⋎ U.val := by
    exact ho.1
  have hd : Proof 0 (π₁ out) (neg ℒₒᵣ T.val ^⋎ U.val) := hx ▸ ho.2
  have hre := impUse_ok hS hT hU
    (show neg ℒₒᵣ T.val∈S by simp [S,C])
    (show U.val∈S by simp [S,C]) hd
  have eN : nativeNegProgram.eval (neg ℒₒᵣ T.val) = T.val := by
    change nativeNegCode (neg ℒₒᵣ T.val) = T.val
    rw [nativeNegCode_exact hT.neg.isUFormula,hT.isUFormula.neg_neg]
  have ew : (⟪(1:V),(1:V)⟫+1 : V) = w.val := by
    simp [w,Bootstrapping.Semiterm.fvar,qqFvar]
  have em : (⟪(1:V),(0:V)⟫+1 : V) = m.val := by
    simp [m,Bootstrapping.Semiterm.fvar,qqFvar]
  have hc : terminalEigenP.eval ⟪g,K,v⟫ = evalImpUse.eval ⟪S,T.val,U.val,π₁ out⟫ := by
    simp only [terminalEigenP,free1,free0,unpack,fstConn,sndConn,Program.eval_call,Program.eval_pair,
      Program.eval_arg,Program.eval_fst,Program.eval_snd,Program.eval_one,Program.eval_zero,
      Program.eval_plus,Program.eval_ins,Program.eval_minus,pi₁_pair,pi₂_pair,ew,em]
    change evalImpUse.eval
      ⟪g ⫽ fstConnEval (π₂ out) ⫽ sndConnEval (π₂ out) ⫽ 0,
        nativeNegProgram.eval (fstConnEval (π₂ out)),sndConnEval (π₂ out),π₁ out⟫ = _
    simp only [hx,fstConnEval,sndConnEval,qqOr,add_tsub_cancel_right,pi₁_pair,pi₂_pair,eN,S,C,
      singleton_eq_insert,emptyset_def]
  rw [hc,evalImpUse]
  exact ⟨hre.1,(derivation_empty _).mp hre.2⟩

/- Input (i,K,v,d), with d an actual native proof of universally open
rank-i premise-list monotonicity. The output is the rank-(i+1) proof. -/
private def dropP : Nat → Program → Program
  | 0, p => p
  | n+1, p => Program.snd (dropP n p)

def monoSuccessorP : Program :=
  let i := Program.fst .arg
  let K := Program.fst (.snd .arg)
  let v := Program.fst (.snd (.snd .arg))
  let d := Program.snd (.snd (.snd .arg))
  let J := Program.snoc K v
  let f := Program.call monoFieldsP (.pair i (.pair K J))
  let G := Program.fst f
  let oK := Program.fst (dropP 1 f)
  let oJ := Program.fst (dropP 2 f)
  let T := Program.fst (dropP 3 f)
  let U := Program.fst (dropP 4 f)
  let A := Program.fst (dropP 5 f)
  let B := Program.fst (dropP 6 f)
  let r := Program.fst (dropP 7 f)
  let nK := Program.fst (dropP 8 f)
  let nJ := dropP 9 f
  let g := shP G
  let di := .call eigenMonoP (.pair G (.pair oK (.pair oJ d)))
  let dt := .call terminalEigenP (.pair g (.pair K v))
  let dq := .call rangeRankP (.pair g (.pair r (.pair i (.pair K (.pair J d)))))
  let out := .call spliceMonotoneP (.pair G (.pair (openP oK) (.pair (openP oJ) (.pair T (.pair U
    (.pair A (.pair B (.pair di (.pair dt dq)))))))))
  .call closeMonotoneP (.pair nK (.pair nJ out))

theorem monoSuccessorP_primrec : Primrec (Native.run monoSuccessorP) := Native.run_primrec _

attribute [local irreducible] rankMatrixP freeP nativeNegProgram shiftFormulaP
  eigenMonoP terminalEigenP rangeRankP spliceMonotoneP closeMonotoneP in
set_option maxHeartbeats 2100000 in
theorem monoSuccessorP_checked (i K v d : V)
    (hd : Proof 0 d (monoTarget i K (concat K v))) :
    Proof 0 (monoSuccessorP.eval ⟪i,K,v,d⟫) (monoTarget (i+1) K (concat K v)) := by
  let J := concat K v
  let P := rankPayload i K
  let Q := rankPayload i J
  let X := rankPayload (i+1) K
  let Y := rankPayload (i+1) J
  let G := Y.free.val
  let g := shift ℒₒᵣ G
  let T := freshTerminal K
  let U := freshTerminal J
  let A := freshQuery i K
  let B := freshQuery i J
  let r := (witnessRange : F V 1).val
  let di := eigenMonoP.eval ⟪G,P.val,Q.val,d⟫
  let dt := terminalEigenP.eval ⟪g,K,v⟫
  let dq := rangeRankP.eval ⟪g,r,i,K,J,d⟫
  let D := spliceMonotoneP.eval ⟪G,P.free.val,Q.free.val,T.val,U.val,A.val,B.val,di,dt,dq⟫
  have hg : IsFormula ℒₒᵣ G := Y.free.isSemiformula
  have hP : IsSemiformula ℒₒᵣ 1 P.val := by exact_mod_cast P.isSemiformula
  have hQ : IsSemiformula ℒₒᵣ 1 Q.val := by exact_mod_cast Q.isSemiformula
  have hX : IsSemiformula ℒₒᵣ 1 X.val := by exact_mod_cast X.isSemiformula
  have hY : IsSemiformula ℒₒᵣ 1 Y.val := by exact_mod_cast Y.isSemiformula
  have hT : IsSemiformula ℒₒᵣ 1 T.val := by exact_mod_cast T.isSemiformula
  have hU : IsSemiformula ℒₒᵣ 1 U.val := by exact_mod_cast U.isSemiformula
  have hA : IsSemiformula ℒₒᵣ 1 A.val := by exact_mod_cast A.isSemiformula
  have hB : IsSemiformula ℒₒᵣ 1 B.val := by exact_mod_cast B.isSemiformula
  have hr : IsSemiformula ℒₒᵣ 1 r := by exact_mod_cast (witnessRange : F V 1).isSemiformula
  have hSP : shift ℒₒᵣ P.val = P.val :=
    congrArg (fun z : F V 1 => z.val) (rankPayload_shift i K)
  have hSQ : shift ℒₒᵣ Q.val = Q.val :=
    congrArg (fun z : F V 1 => z.val) (rankPayload_shift i J)
  have eG : shiftFormulaP.eval G = g := shiftFormulaOut_exact G hg.isUFormula
  have hprev : Proof 0 d (^∀ (neg ℒₒᵣ P.val ^⋎ Q.val)) := hd
  have hi : PA.DerivationOf di (C G (neg ℒₒᵣ P.free.val) Q.free.val) :=
    eigenMonoP_checked hg hP hQ hSP hSQ hprev
  have ht : PA.DerivationOf dt (C g (neg ℒₒᵣ T.free.val) U.free.val) :=
    terminalEigenP_checked g K v hg.shift
  have eA : A.free.val = ^∀ (neg ℒₒᵣ r ^⋎ P.val) := by
    rw [show A.free = ∀' ((witnessRange : F V 1) ➝ P) from freshQuery_open i K]; rfl
  have eB : B.free.val = ^∀ (neg ℒₒᵣ r ^⋎ Q.val) := by
    rw [show B.free = ∀' ((witnessRange : F V 1) ➝ Q) from freshQuery_open i J]; rfl
  have hq : PA.DerivationOf dq (C g (neg ℒₒᵣ A.free.val) B.free.val) := by
    rw [eA,eB]
    exact rangeRankP_checked hg.shift hr hd
  have hD := spliceMonotoneP_checked hg hP.free hQ.free hT hU hA hB hi ht hq
  have ex : X.free.val = P.free.val ^⋎ (^∃ (T.val ^⋏ A.val)) := by
    rw [show X.free = P.free ⋎ (∃' (T ⋏ A)) from openedRank_successor i K]; rfl
  have ey : Y.free.val = Q.free.val ^⋎ (^∃ (U.val ^⋏ B.val)) := by
    rw [show Y.free = Q.free ⋎ (∃' (U ⋏ B)) from openedRank_successor i J]; rfl
  change PA.DerivationOf D (C G (neg ℒₒᵣ (P.free.val ^⋎ (^∃ (T.val ^⋏ A.val))))
        (Q.free.val ^⋎ (^∃ (U.val ^⋏ B.val)))) at hD
  rw [←ex,←ey] at hD
  have eC : C G (neg ℒₒᵣ X.free.val) Y.free.val =
      insert (neg ℒₒᵣ X.free.val) ({Y.free.val}:V) := by
    apply mem_ext
    intro z
    simp [C,G]; tauto
  rw [eC] at hD
  have hOut : Proof 0 (closeMonotoneP.eval ⟪X.val,Y.val,D⟫)
      (monoTarget (i+1) K J) := closeMonotoneP_checked hX hY hD
  have ep := monoFieldsP_exact i K J
  have ef (w : F V 1) : freeP.eval w.val = w.free.val :=
    freeP_exact (by exact_mod_cast w.isSemiformula)
  have ec : monoSuccessorP.eval ⟪i,K,v,d⟫ = closeMonotoneP.eval ⟪X.val,Y.val,D⟫ := by
    simp only [monoSuccessorP,dropP,openP,shP,Program.eval_call,
      Program.eval_pair,Program.eval_arg,Program.eval_fst,Program.eval_snd,Program.eval_snoc,
      pi₁_pair,pi₂_pair]
    rw [show concat K v = J from rfl]
    rw [ep]
    simp only [pi₁_pair,pi₂_pair,ef]
    change closeMonotoneP.eval ⟪X.val,Y.val,_⟫ = _
    rw [eG]
  rw [ec]
  exact hOut

#print axioms monoSuccessorP_checked

#print axioms terminalEigenP_checked
#print axioms monoSuccessorP_primrec

end
end PropSnd.NumeralRule.NativeDeductionMonoSuccessor

