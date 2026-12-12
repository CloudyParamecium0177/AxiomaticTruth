import PropSnd.NumeralRule.NativeEqualityTransportQuantPR

import PropSnd.NumeralRule.NativeProofTermSpecialize
import PropSnd.NumeralRule.NativeStepTerminalCompose
import PropSnd.NumeralRule.NativeOpenRankMonoPR

namespace PropSnd.NumeralRule.NativeDeductionRangeMonotone
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram NativeEqualityTransportBoolPR
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private def C (g a b : V) := insert g (insert a ({b}:V))
private def tag (i : Nat) (s x : Program) : Program := .plus (.pair s (.pair (.constant i) x)) .one
private def orP (x y : Program) : Program := .plus (.pair (.constant 5) (.pair x y)) .one
private def negP (p : Program) : Program := .call nativeNegProgram p
private def openP (p : Program) : Program := .call freeP p
private def shP (p : Program) : Program := .call shiftFormulaP p

def rangeMonoP : Program :=
  let g := Program.fst .arg
  let r := Program.fst (.snd .arg)
  let p := Program.fst (.snd (.snd .arg))
  let q := Program.fst (.snd (.snd (.snd .arg)))
  let d := Program.snd (.snd (.snd (.snd .arg)))
  let rOpen := openP r
  let nrOpen := negP rOpen
  let gOpen := shP g
  let idProof := tag 0 (.ins gOpen (.ins rOpen (.ins nrOpen .zero))) rOpen
  let mid := .call orTransportP (.pair gOpen (.pair nrOpen (.pair (openP p) (.pair nrOpen
    (.pair (openP q) (.pair idProof d))))))
  .call allTransportP (.pair g (.pair (orP (negP r) p) (.pair (orP (negP r) q) mid)))

theorem rangeMonoP_primrec : Primrec (Native.run rangeMonoP) := Native.run_primrec _

open private free_neg from PropSnd.NumeralRule.NativeEqualityTransportQuantPR

private theorem free_or {p q : V} (hp : IsSemiformula ℒₒᵣ 1 p) (hq : IsSemiformula ℒₒᵣ 1 q) :
    free ℒₒᵣ (p ^⋎ q) = free ℒₒᵣ p ^⋎ free ℒₒᵣ q := by
  unfold free substs1
  rw [shift_or hp.isUFormula hq.isUFormula,substs_or hp.shift.isUFormula hq.shift.isUFormula]

set_option maxHeartbeats 850000 in
theorem rangeMonoP_checked {g r p q d : V}
    (hg : IsFormula ℒₒᵣ g) (hr : IsSemiformula ℒₒᵣ 1 r)
    (hp : IsSemiformula ℒₒᵣ 1 p) (hq : IsSemiformula ℒₒᵣ 1 q)
    (hd : PA.DerivationOf d (C (shift ℒₒᵣ g) (neg ℒₒᵣ (free ℒₒᵣ p)) (free ℒₒᵣ q))) :
    PA.DerivationOf (rangeMonoP.eval ⟪g,r,p,q,d⟫)
      (C g (neg ℒₒᵣ (^∀ (neg ℒₒᵣ r ^⋎ p))) (^∀ (neg ℒₒᵣ r ^⋎ q))) := by
  let G := shift ℒₒᵣ g
  let R := free ℒₒᵣ r
  let N := neg ℒₒᵣ R
  let P := free ℒₒᵣ p
  let Q := free ℒₒᵣ q
  let dI := axL (C G R N) R
  have hI : PA.DerivationOf dI (C G (neg ℒₒᵣ N) N) := by
    rw [hr.free.isUFormula.neg_neg]
    refine ⟨by simp [dI,R],Theory.Derivation.axL ?_ ?_ ?_⟩
    · simp [C,G,R,N,hg.shift,hr.free]
    · simp [C]
    · simp [C,N]
  let dM := orTransportP.eval ⟪G,N,P,N,Q,dI,d⟫
  have hMid := orTransportP_checked hg.shift hr.free.neg hp.free hr.free.neg hq.free hI hd
  have hM : PA.DerivationOf dM
      (C G (neg ℒₒᵣ (free ℒₒᵣ (neg ℒₒᵣ r ^⋎ p))) (free ℒₒᵣ (neg ℒₒᵣ r ^⋎ q))) := by
    rw [free_or hr.neg hp,free_or hr.neg hq,free_neg hr]
    exact hMid
  have hp' : IsSemiformula ℒₒᵣ 1 (neg ℒₒᵣ r ^⋎ p) := by simp [hr,hp]
  have hq' : IsSemiformula ℒₒᵣ 1 (neg ℒₒᵣ r ^⋎ q) := by simp [hr,hq]
  have hOut := allTransportP_checked hg hp' hq' hM
  change PA.DerivationOf _ (C g (neg ℒₒᵣ (^∀ (neg ℒₒᵣ r ^⋎ p))) (^∀ (neg ℒₒᵣ r ^⋎ q))) at hOut
  have en : nativeNegProgram.eval r = neg ℒₒᵣ r := nativeNegCode_exact hr.isUFormula
  have eN : nativeNegProgram.eval R = N := nativeNegCode_exact hr.free.isUFormula
  have eG : shiftFormulaP.eval g = G := shiftFormulaOut_exact g hg.isUFormula
  simpa only [rangeMonoP,tag,orP,openP,negP,shP,Program.eval_plus,
    Program.eval_pair,Program.eval_fst,Program.eval_snd,Program.eval_call,Program.eval_ins,
    Program.eval_arg,Program.eval_zero,Program.eval_one,Program.eval_constant,
    pi₁_pair,pi₂_pair,Nat.cast_zero,Nat.cast_ofNat,freeP_exact hr,freeP_exact hp,freeP_exact hq,eN,eG,en,
    qqOr,axL,C,dI,dM,G,R,N,P,Q,singleton_eq_insert,emptyset_def] using hOut

open private impUse from PropSnd.NumeralRule.NativeStepTerminalCompose

private def evalImpUse : Program :=
  impUse (.fst .arg) (.fst (.snd .arg)) (.fst (.snd (.snd .arg))) (.snd (.snd (.snd .arg)))

private def eigenP : Program := .plus (.pair .one .zero) .one
private def allP (p : Program) : Program := .plus (.pair (.constant 6) p) .one

/-- Input ⟪g,r,p,q,d⟫; d proves ∀x(p(x)→q(x)). The same actual
proof is specialized at the eigenvariable; no proof search or
bounded iteration over instances is used. -/
def rangeFromUniversalP : Program :=
  let g := Program.fst .arg
  let r := Program.fst (.snd .arg)
  let p := Program.fst (.snd (.snd .arg))
  let q := Program.fst (.snd (.snd (.snd .arg)))
  let d := Program.snd (.snd (.snd (.snd .arg)))
  let src := allP (orP (negP p) q)
  let ea := .fst (.call NativeProofTermSpecialize.specializeTermState (.pair (.pair d src) eigenP))
  let S := .ins (shP g) (.ins (negP (openP p)) (.ins (openP q) .zero))
  let dn := .call evalImpUse (.pair S (.pair (openP p) (.pair (openP q) ea)))
  .call rangeMonoP (.pair g (.pair r (.pair p (.pair q dn))))

theorem rangeFromUniversalP_primrec : Primrec (Native.run rangeFromUniversalP) :=
  Native.run_primrec _

attribute [local irreducible] rangeMonoP NativeProofTermSpecialize.specializeTermState
  nativeNegProgram shiftFormulaP freeP in
set_option maxRecDepth 4500 in
set_option maxHeartbeats 1300000 in
theorem rangeFromUniversalP_checked {g r p q d : V}
    (hg : IsFormula ℒₒᵣ g) (hr : IsSemiformula ℒₒᵣ 1 r)
    (hp : IsSemiformula ℒₒᵣ 1 p) (hq : IsSemiformula ℒₒᵣ 1 q)
    (hsp : shift ℒₒᵣ p = p) (hsq : shift ℒₒᵣ q = q)
    (hd : Proof 0 d (^∀ (neg ℒₒᵣ p ^⋎ q))) :
    PA.DerivationOf (rangeFromUniversalP.eval ⟪g,r,p,q,d⟫)
      (C g (neg ℒₒᵣ (^∀ (neg ℒₒᵣ r ^⋎ p))) (^∀ (neg ℒₒᵣ r ^⋎ q))) := by
  let O : V := neg ℒₒᵣ p ^⋎ q
  let t : V := ^&0
  let E := NativeProofTermSpecialize.specializeTermState.eval ⟪⟪d,(^∀ O : V)⟫,t⟫
  have hO : IsSemiformula ℒₒᵣ 1 O := by simp [O,hp,hq]
  have ht : IsTerm ℒₒᵣ t := by simp [t]
  have he := NativeProofTermSpecialize.specializeTermState_checked (K:=(0:V)) (d:=d) hO ht hd
  have eo : substs1 ℒₒᵣ t O = neg ℒₒᵣ (free ℒₒᵣ p) ^⋎ free ℒₒᵣ q := by
    have hs : shift ℒₒᵣ O = O := by
      unfold O
      rw [shift_or hp.neg.isUFormula hq.isUFormula,shift_neg hp,hsp,hsq]
    calc
      substs1 ℒₒᵣ t O = free ℒₒᵣ O := by simp only [free,t,hs]
      _ = _ := by unfold O; rw [free_or hp.neg hq,free_neg hp]
  have hE : Proof 0 (π₁ E) (neg ℒₒᵣ (free ℒₒᵣ p) ^⋎ free ℒₒᵣ q) :=
    (he.1.trans eo) ▸ he.2
  let S := C (shift ℒₒᵣ g) (neg ℒₒᵣ (free ℒₒᵣ p)) (free ℒₒᵣ q)
  have hS : IsFormulaSet ℒₒᵣ S := by simp [S,C,hg.shift,hp.free,hq.free]
  let a := evalImpUse.eval ⟪S,free ℒₒᵣ p,free ℒₒᵣ q,π₁ E⟫
  have ha₀ := impUse_ok hS hp.free hq.free
    (show neg ℒₒᵣ (free ℒₒᵣ p) ∈ S by simp [S,C])
    (show free ℒₒᵣ q ∈ S by simp [S,C]) hE
  have ha : PA.DerivationOf a S := by
    unfold a evalImpUse
    exact ⟨ha₀.1,(derivation_empty _).mp ha₀.2⟩
  have hOut := rangeMonoP_checked hg hr hp hq ha
  have en : nativeNegProgram.eval p = neg ℒₒᵣ p := nativeNegCode_exact hp.isUFormula
  have ef : nativeNegProgram.eval (free ℒₒᵣ p) = neg ℒₒᵣ (free ℒₒᵣ p) :=
    nativeNegCode_exact hp.free.isUFormula
  have es : shiftFormulaP.eval g = shift ℒₒᵣ g := shiftFormulaOut_exact g hg.isUFormula
  simpa only [rangeFromUniversalP,shP,openP,negP,orP,allP,eigenP,Program.eval_plus,
    Program.eval_pair,Program.eval_fst,Program.eval_snd,Program.eval_call,Program.eval_ins,
    Program.eval_arg,Program.eval_zero,Program.eval_one,Program.eval_constant,
    pi₁_pair,pi₂_pair,Nat.cast_zero,Nat.cast_ofNat,freeP_exact hp,freeP_exact hq,en,ef,es,
    S,C,O,t,E,a,qqOr,qqAll,qqFvar,singleton_eq_insert,emptyset_def] using hOut

open NativeOpenRankMono
open private oneMatrix_closed from PropSnd.NumeralRule.WitnessTupleActualPrepend
private abbrev Base := WitnessVectorBase.vectorNamedProvability

/-- The previous-rank monotonicity certificate, without a truth predicate. -/
def monoTarget (i K J : V) :=
  (^∀ (neg ℒₒᵣ (rankMatrix Base i K).val ^⋎ (rankMatrix Base i J).val) : V)

private theorem matrix_shift (i K : V) :
    shift ℒₒᵣ (rankMatrix Base i K).val = (rankMatrix Base i K).val := by
  exact congrArg (fun f : Bootstrapping.Semiformula V ℒₒᵣ 1 => f.val)
    (oneMatrix_closed (Internal.only_template Base K i))

/-- Input ⟪g,r,i,K,J,d⟫. Compile the actual rank-query witness clause
from an actual universally quantified premise-list certificate. -/
def rangeRankP : Program :=
  let g := Program.fst .arg
  let r := Program.fst (.snd .arg)
  let i := Program.fst (.snd (.snd .arg))
  let t := Program.snd (.snd (.snd .arg))
  let K := Program.fst t
  let J := Program.fst (.snd t)
  let d := Program.snd (.snd t)
  .call rangeFromUniversalP (.pair g (.pair r
    (.pair (.call (rankMatrixP Base) (.pair i K)) (.pair (.call (rankMatrixP Base) (.pair i J)) d))))

theorem rangeRankP_checked {g r i K J d : V}
    (hg : IsFormula ℒₒᵣ g) (hr : IsSemiformula ℒₒᵣ 1 r)
    (hd : Proof 0 d (monoTarget i K J)) :
    let P := (rankMatrix Base i K).val
    let Q := (rankMatrix Base i J).val
    PA.DerivationOf (rangeRankP.eval ⟪g,r,i,K,J,d⟫)
      (C g (neg ℒₒᵣ (^∀ (neg ℒₒᵣ r ^⋎ P))) (^∀ (neg ℒₒᵣ r ^⋎ Q))) := by
  have hP : IsSemiformula ℒₒᵣ 1 (rankMatrix Base i K).val := by exact_mod_cast (rankMatrix Base i K).isSemiformula
  have hQ : IsSemiformula ℒₒᵣ 1 (rankMatrix Base i J).val := by exact_mod_cast (rankMatrix Base i J).isSemiformula
  simpa only [rangeRankP,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,pi₁_pair,pi₂_pair,rankMatrixP_eval] using
      rangeFromUniversalP_checked hg hr hP hQ (matrix_shift i K) (matrix_shift i J) hd



private def andP (x y : Program) : Program := .plus (.pair (.constant 4) (.pair x y)) .one
private def exP (p : Program) : Program := .plus (.pair (.constant 7) p) .one

/-- Compile the actual fresh branch and merge its result with the inherited branch.
The fresh input leaves are exactly the opened terminal and range-query sequents.
Input ⟪g,L,R,T,U,A,B,di,dt,dq⟫; no boundedness assumption on any formula code. -/
def spliceMonotoneP : Program :=
  let g := Program.fst .arg
  let L := Program.fst (.snd .arg)
  let R := Program.fst (.snd (.snd .arg))
  let s := Program.snd (.snd (.snd .arg))
  let T := Program.fst s
  let U := Program.fst (.snd s)
  let A := Program.fst (.snd (.snd s))
  let t := Program.snd (.snd (.snd s))
  let B := Program.fst t
  let di := Program.fst (.snd t)
  let dt := Program.fst (.snd (.snd t))
  let dq := Program.snd (.snd (.snd t))
  let dAnd := .call andTransportP (.pair (shP g) (.pair (openP T) (.pair (openP A)
    (.pair (openP U) (.pair (openP B) (.pair dt dq))))))
  let dEx := .call exTransportP (.pair g (.pair (andP T A) (.pair (andP U B) dAnd)))
  .call orTransportP (.pair g (.pair L (.pair (exP (andP T A)) (.pair R
    (.pair (exP (andP U B)) (.pair di dEx))))))

theorem spliceMonotoneP_primrec : Primrec (Native.run spliceMonotoneP) := Native.run_primrec _

private theorem free_and {p q : V} (hp : IsSemiformula ℒₒᵣ 1 p) (hq : IsSemiformula ℒₒᵣ 1 q) :
    free ℒₒᵣ (p ^⋏ q) = free ℒₒᵣ p ^⋏ free ℒₒᵣ q := by
  unfold free substs1
  rw [shift_and hp.isUFormula hq.isUFormula,substs_and hp.shift.isUFormula hq.shift.isUFormula]

attribute [local irreducible] andTransportP exTransportP orTransportP freeP shiftFormulaP in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem spliceMonotoneP_checked {g L R T U A B di dt dq : V}
    (hg : IsFormula ℒₒᵣ g) (hL : IsFormula ℒₒᵣ L) (hR : IsFormula ℒₒᵣ R)
    (hT : IsSemiformula ℒₒᵣ 1 T) (hU : IsSemiformula ℒₒᵣ 1 U)
    (hA : IsSemiformula ℒₒᵣ 1 A) (hB : IsSemiformula ℒₒᵣ 1 B)
    (hi : PA.DerivationOf di (C g (neg ℒₒᵣ L) R))
    (ht : PA.DerivationOf dt (C (shift ℒₒᵣ g) (neg ℒₒᵣ (free ℒₒᵣ T)) (free ℒₒᵣ U)))
    (hq : PA.DerivationOf dq (C (shift ℒₒᵣ g) (neg ℒₒᵣ (free ℒₒᵣ A)) (free ℒₒᵣ B))) :
    PA.DerivationOf (spliceMonotoneP.eval ⟪g,L,R,T,U,A,B,di,dt,dq⟫)
      (C g (neg ℒₒᵣ (L ^⋎ (^∃ (T ^⋏ A)))) (R ^⋎ (^∃ (U ^⋏ B)))) := by
  have dAnd := andTransportP_checked hg.shift hT.free hA.free hU.free hB.free ht hq
  have hTA : IsSemiformula ℒₒᵣ 1 (T ^⋏ A) := by simp [hT,hA]
  have hUB : IsSemiformula ℒₒᵣ 1 (U ^⋏ B) := by simp [hU,hB]
  have dAnd' : PA.DerivationOf
      (andTransportP.eval ⟪shift ℒₒᵣ g,free ℒₒᵣ T,free ℒₒᵣ A,free ℒₒᵣ U,free ℒₒᵣ B,dt,dq⟫)
      (C (shift ℒₒᵣ g) (neg ℒₒᵣ (free ℒₒᵣ (T ^⋏ A))) (free ℒₒᵣ (U ^⋏ B))) := by
    rw [free_and hT hA,free_and hU hB]; exact dAnd
  have dEx := exTransportP_checked hg hTA hUB dAnd'
  have hX : IsFormula ℒₒᵣ (^∃ (T ^⋏ A)) := by simp [hTA]
  have hY : IsFormula ℒₒᵣ (^∃ (U ^⋏ B)) := by simp [hUB]
  have dOut := orTransportP_checked hg hL hX hR hY hi dEx
  change PA.DerivationOf _ (C g (neg ℒₒᵣ (L ^⋎ (^∃ (T ^⋏ A)))) (R ^⋎ (^∃ (U ^⋏ B)))) at dOut
  have es : shiftFormulaP.eval g = shift ℒₒᵣ g := shiftFormulaOut_exact g hg.isUFormula
  simpa only [spliceMonotoneP,shP,openP,andP,exP,Program.eval_plus,
    Program.eval_pair,Program.eval_fst,Program.eval_snd,Program.eval_call,
    Program.eval_arg,Program.eval_one,Program.eval_constant,pi₁_pair,pi₂_pair,
    Nat.cast_ofNat,freeP_exact hT,freeP_exact hU,freeP_exact hA,freeP_exact hB,es,qqAnd,qqEx] using dOut



/-- Close the arbitrary previous-free-name predicate pair at its outer bound
slot; uses only weakening, disjunction introduction and native universal intro. -/
def closeMonotoneP : Program :=
  let p := Program.fst .arg
  let q := Program.fst (.snd .arg)
  let d := Program.snd (.snd .arg)
  let f := orP (negP p) q
  let P := negP (openP p)
  let Q := openP q
  let b := orP P Q
  let S := .ins b .zero
  let w := tag 6 (.ins P (.ins Q S)) d
  let e := tag 3 S (.pair P (.pair Q w))
  .call nativeAllIntroP (.pair f e)

theorem closeMonotoneP_primrec : Primrec (Native.run closeMonotoneP) := Native.run_primrec _

attribute [local irreducible] nativeAllIntroP nativeNegProgram freeP in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem closeMonotoneP_checked {p q d : V}
    (hp : IsSemiformula ℒₒᵣ 1 p) (hq : IsSemiformula ℒₒᵣ 1 q)
    (hd : PA.DerivationOf d (insert (neg ℒₒᵣ (free ℒₒᵣ p)) ({free ℒₒᵣ q}:V))) :
    Proof 0 (closeMonotoneP.eval ⟪p,q,d⟫) (^∀ (neg ℒₒᵣ p ^⋎ q)) := by
  let f := neg ℒₒᵣ p ^⋎ q
  let P := neg ℒₒᵣ (free ℒₒᵣ p)
  let Q := free ℒₒᵣ q
  let b := P ^⋎ Q
  let S : V := {b}
  let w := Bootstrapping.wkRule (insert P (insert Q S)) d
  let e := Bootstrapping.orIntro S P Q w
  have hP : IsFormula ℒₒᵣ P := hp.free.neg
  have hQ : IsFormula ℒₒᵣ Q := hq.free
  have hF : IsSemiformula ℒₒᵣ 1 f := by simp [f,hp,hq]
  have hS : IsFormulaSet ℒₒᵣ S := by simp [S,b,hP,hQ]
  have hw : PA.DerivationOf w (insert P (insert Q S)) := by
    refine ⟨by simp [w],Theory.Derivation.wkRule (by simp [hS,hP,hQ]) ?_ hd⟩
    intro x hx
    simp [P,Q] at hx ⊢
    tauto
  have he : PA.Proof e b :=
    ⟨by simp [e,S],Theory.Derivation.orIntro (by simp [S,b]) hw⟩
  have eB : free ℒₒᵣ f = b := by unfold f b P Q; rw [free_or hp.neg hq,free_neg hp]
  have hE : Proof 0 e (free ℒₒᵣ f) := by
    rw [eB,proof_empty]
    exact he
  have hOut := nativeAllIntroP_ok hF hE
  have en : nativeNegProgram.eval p = neg ℒₒᵣ p := nativeNegCode_exact hp.isUFormula
  have ef : nativeNegProgram.eval (free ℒₒᵣ p) = P := nativeNegCode_exact hp.free.isUFormula
  simpa only [closeMonotoneP,tag,openP,orP,negP,Program.eval_plus,Program.eval_pair,
    Program.eval_fst,Program.eval_snd,Program.eval_call,Program.eval_ins,Program.eval_arg,
    Program.eval_zero,Program.eval_one,Program.eval_constant,pi₁_pair,pi₂_pair,freeP_exact hp,
    freeP_exact hq,Nat.cast_ofNat,en,ef,f,P,Q,b,S,w,e,qqOr,
    Bootstrapping.wkRule,Bootstrapping.orIntro,singleton_eq_insert,emptyset_def] using hOut


/-- Input ⟪g,p,q,d⟫; d proves ∀x(p(x)→q(x)). The same actual
proof is specialized at the eigenvariable; no proof search or
bounded iteration over instances is used. -/
def eigenMonoP : Program :=
  let g := Program.fst .arg
  let p := Program.fst (.snd .arg)
  let q := Program.fst (.snd (.snd .arg))
  let d := Program.snd (.snd (.snd .arg))
  let src := allP (orP (negP p) q)
  let ea := .fst (.call NativeProofTermSpecialize.specializeTermState (.pair (.pair d src) eigenP))
  let S := .ins (g) (.ins (negP (openP p)) (.ins (openP q) .zero))
  .call evalImpUse (.pair S (.pair (openP p) (.pair (openP q) ea)))

theorem eigenMonoP_primrec : Primrec (Native.run eigenMonoP) :=
  Native.run_primrec _

attribute [local irreducible] NativeProofTermSpecialize.specializeTermState
  nativeNegProgram shiftFormulaP freeP in
set_option maxRecDepth 4500 in
set_option maxHeartbeats 1300000 in
theorem eigenMonoP_checked {g p q d : V}
    (hg : IsFormula ℒₒᵣ g)
    (hp : IsSemiformula ℒₒᵣ 1 p) (hq : IsSemiformula ℒₒᵣ 1 q)
    (hsp : shift ℒₒᵣ p = p) (hsq : shift ℒₒᵣ q = q)
    (hd : Proof 0 d (^∀ (neg ℒₒᵣ p ^⋎ q))) :
    PA.DerivationOf (eigenMonoP.eval ⟪g,p,q,d⟫)
      (C g (neg ℒₒᵣ (free ℒₒᵣ p)) (free ℒₒᵣ q)) := by
  let O : V := neg ℒₒᵣ p ^⋎ q
  let t : V := ^&0
  let E := NativeProofTermSpecialize.specializeTermState.eval ⟪⟪d,(^∀ O : V)⟫,t⟫
  have hO : IsSemiformula ℒₒᵣ 1 O := by simp [O,hp,hq]
  have ht : IsTerm ℒₒᵣ t := by simp [t]
  have he := NativeProofTermSpecialize.specializeTermState_checked (K:=(0:V)) (d:=d) hO ht hd
  have eo : substs1 ℒₒᵣ t O = neg ℒₒᵣ (free ℒₒᵣ p) ^⋎ free ℒₒᵣ q := by
    have hs : shift ℒₒᵣ O = O := by
      unfold O
      rw [shift_or hp.neg.isUFormula hq.isUFormula,shift_neg hp,hsp,hsq]
    calc
      substs1 ℒₒᵣ t O = free ℒₒᵣ O := by simp only [free,t,hs]
      _ = _ := by unfold O; rw [free_or hp.neg hq,free_neg hp]
  have hE : Proof 0 (π₁ E) (neg ℒₒᵣ (free ℒₒᵣ p) ^⋎ free ℒₒᵣ q) :=
    (he.1.trans eo) ▸ he.2
  let S := C g (neg ℒₒᵣ (free ℒₒᵣ p)) (free ℒₒᵣ q)
  have hS : IsFormulaSet ℒₒᵣ S := by simp [S,C,hg,hp.free,hq.free]
  let a := evalImpUse.eval ⟪S,free ℒₒᵣ p,free ℒₒᵣ q,π₁ E⟫
  have ha₀ := impUse_ok hS hp.free hq.free
    (show neg ℒₒᵣ (free ℒₒᵣ p) ∈ S by simp [S,C])
    (show free ℒₒᵣ q ∈ S by simp [S,C]) hE
  have ha : PA.DerivationOf a S := by
    unfold a evalImpUse
    exact ⟨ha₀.1,(derivation_empty _).mp ha₀.2⟩
  have en : nativeNegProgram.eval p = neg ℒₒᵣ p := nativeNegCode_exact hp.isUFormula
  have ef : nativeNegProgram.eval (free ℒₒᵣ p) = neg ℒₒᵣ (free ℒₒᵣ p) :=
    nativeNegCode_exact hp.free.isUFormula
  simpa only [eigenMonoP,openP,negP,orP,allP,eigenP,Program.eval_plus,
    Program.eval_pair,Program.eval_fst,Program.eval_snd,Program.eval_call,Program.eval_ins,
    Program.eval_arg,Program.eval_zero,Program.eval_one,Program.eval_constant,
    pi₁_pair,pi₂_pair,Nat.cast_zero,Nat.cast_ofNat,freeP_exact hp,freeP_exact hq,en,ef,
    S,C,O,t,E,a,qqOr,qqAll,qqFvar,singleton_eq_insert,emptyset_def] using ha



end
end PropSnd.NumeralRule.NativeDeductionRangeMonotone
