import PropSnd.NumeralRule.NativeUniversalHypIntroPR
import PropSnd.NumeralRule.NativeOpaqueCollapseRules
import PropSnd.NumeralRule.NativeLobOpaqueGuardFunctionalPR
import PropSnd.NumeralRule.NativeAtomicTransportCertificate

namespace PropSnd.NumeralRule.NativeOpaqueCollapse
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic NativeOpen NativeShiftProgram NativeFixedNormalize FinitePAProof
open NativeAtomicTransportPR NativeTermEqualityLeafPR
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 260000
set_option maxRecDepth 3500

private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : Nat) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev Term (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :=
  Bootstrapping.Term V ℒₒᵣ

open private bin negP from PropSnd.NumeralRule.NativeOpaqueCollapseRules

private def argG : Program := .fst .arg
private def argA : Program := .fst (.snd .arg)
private def argT : Program := .fst (.snd (.snd .arg))
private def argHit : Program := .fst (.snd (.snd (.snd .arg)))
private def argFun : Program := .snd (.snd (.snd (.snd .arg)))
private def impP (p q : Program) := bin 5 (negP p) q
private def allP (p : Program) := Program.plus (.pair (.constant 6) p) .one
private def subP (t p : Program) := Program.call substs1P (.pair t p)

private def innerP := impP argG argA
private def lhsP := allP innerP
private def rhsP := subP argT argA

def forwardP : Program :=
  let mid := subP argT argG
  let major := .call universalImpProgram (.pair innerP argT)
  .call groundMiddleP (.pair lhsP (.pair mid (.pair rhsP (.pair major argHit))))

private theorem impP_eval (p q : Program) (u : V) (hp : IsUFormula ℒₒᵣ (p.eval u)) :
    (impP p q).eval u = neg ℒₒᵣ (p.eval u) ^⋎ q.eval u := by
  have h : nativeNegProgram.eval (p.eval u) = neg ℒₒᵣ (p.eval u) := nativeNegCode_exact hp
  simp [impP,bin,negP,qqOr,h]

private theorem allP_eval (p : Program) (u : V) :
    (allP p).eval u = ^∀ (p.eval u) := by simp [allP,qqAll]

private theorem subP_eval (t p : Program) (u : V)
    (ht : IsTerm ℒₒᵣ (t.eval u)) (hp : IsSemiformula ℒₒᵣ 1 (p.eval u)) :
    (subP t p).eval u = substs1 ℒₒᵣ (t.eval u) (p.eval u) := by
  simp only [subP,Program.eval_call,Program.eval_pair]
  exact substs1P_exact ht hp

private theorem innerP_eval (G A : F V 1) (t : Term V) (d e : V) :
    innerP.eval ⟪G.val,A.val,t.val,d,e⟫ = (G ➝ A).val := by
  unfold innerP
  rw [impP_eval]
  · simp [argG,argA,Semiformula.imp_def]
  · simp [argG, G.isSemiformula.isUFormula]

attribute [local irreducible] universalImpProgram groundMiddleP substs1P
theorem forwardP_checked (G A : F V 1) (t : Term V) (d e : V)
    (hd : Proof 0 d (G.subst ![t]).val) :
    Proof 0 (forwardP.eval ⟪G.val,A.val,t.val,d,e⟫)
      (neg ℒₒᵣ (∀' (G ➝ A)).val ^⋎ (A.subst ![t]).val) := by
  let L := (∀' (G ➝ A)).val
  let H := (G.subst ![t]).val
  let R := (A.subst ![t]).val
  let M := (G ➝ A).val
  let u : V := ⟪G.val,A.val,t.val,d,e⟫
  have hM : IsSemiformula ℒₒᵣ 1 M := (G ➝ A).isSemiformula_one
  have et : argT.eval u = t.val := by simp [argT,u]
  have eg : argG.eval u = G.val := by simp [argG,u]
  have ea : argA.eval u = A.val := by simp [argA,u]
  have ei : innerP.eval u = M := innerP_eval G A t d e
  have eR : rhsP.eval u = R := by
    unfold rhsP
    rw [subP_eval,et,ea]
    · rfl
    · rw [et]; exact t.isSemiterm
    · rw [ea]; exact A.isSemiformula_one
  have eH : (subP argT argG).eval u = H := by
    rw [subP_eval,et,eg]
    · rfl
    · rw [et]; exact t.isSemiterm
    · rw [eg]; exact G.isSemiformula_one
  have eL : lhsP.eval u = L := by rw [lhsP,allP_eval,ei]; rfl
  have eh : argHit.eval u = d := by simp [argHit,u]
  have ew : forwardP.eval u = groundMiddleP.eval ⟪L,H,R,universalImpProgram.eval ⟪M,t.val⟫,d⟫ := by
    simp only [forwardP,Program.eval_call,Program.eval_pair,eL,eH,eR,ei,et,eh]
  rw [ew]
  have hx : substs1 ℒₒᵣ t.val M = neg ℒₒᵣ H ^⋎ R := by
    change ((G ➝ A).subst ![t]).val = _
    rw [Bootstrapping.Semiformula.substs_imp (L:=ℒₒᵣ),Bootstrapping.Semiformula.imp_def (L:=ℒₒᵣ)]
    rfl
  have hm := universalImpProgram_checked hM t.isSemiterm
  rw [hx] at hm
  exact groundMiddleP_checked (∀' (G ➝ A)).isSemiformula
    (G.subst ![t]).isSemiformula (A.subst ![t]).isSemiformula hm hd

private def eigenP : Program := .plus (.pair .one .zero) .one
private def bound0P : Program := .plus (.pair .zero .zero) .one
private theorem eigen_eval (z : V) :
    eigenP.eval z = (Bootstrapping.Semiterm.fvar (L:=ℒₒᵣ) (0:V) : Term V).val := by
  simp [eigenP,Bootstrapping.Semiterm.fvar,qqFvar]
private theorem bound0_eval (z : V) :
    bound0P.eval z = (Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ) (0:Fin 1)).val := by
  simp [bound0P,Bootstrapping.Semiterm.bvar,qqBvar]

private def eqEigenP := rawEqP argT eigenP
private def eqBoundP := rawEqP argT bound0P
private def iffMatP := bin 4 (impP argG eqBoundP) (impP eqBoundP argG)
private def openGuardP := Program.call freeP argG
private def openPayloadP := Program.call freeP argA
private def openEqImpP := impP openGuardP eqEigenP
private def openEqRevP := impP eqEigenP openGuardP
private def openIffProofP := Program.call universalElimProgram
  (.pair argFun (.pair iffMatP (.pair eigenP (subP eigenP iffMatP))))
private def openToEqP := Program.call conjLeftP (.pair openEqImpP (.pair openEqRevP openIffProofP))
private def termTransportP := Program.call fullEqualityTransportP
  (.pair (.call shiftFormulaP argA) (.pair argT eigenP))
private def reverseBodyP := Program.call guardTransportP
  (.pair (.call shiftFormulaP rhsP) (.pair openGuardP
    (.pair eqEigenP (.pair openPayloadP (.pair openToEqP termTransportP)))))
def reverseP : Program := Program.call nativeAllWithHypP (.pair rhsP (.pair innerP reverseBodyP))

private theorem imp_free (G A : F V 1) : (G ➝ A).free = G.free ➝ A.free := by
  simp [Bootstrapping.Semiformula.free]

attribute [local irreducible] fullEqualityTransportP guardTransportP conjLeftP nativeAllWithHypP shiftFormulaP
set_option maxHeartbeats 500000 in
theorem reverseP_checked (G A : F V 1) (t : Term V) (d e : V)
    (hG : G.shift = G) (hts : t.shift = t) (htb : t.bShift.val = t.val)
    (he : Proof 0 e (∀' (G ⭤ (t.bShift ≐ Bootstrapping.Semiterm.bvar 0))).val) :
    Proof 0 (reverseP.eval ⟪G.val,A.val,t.val,d,e⟫)
      (neg ℒₒᵣ (A.subst ![t]).val ^⋎ (∀' (G ➝ A)).val) := by
  let u : V := ⟪G.val,A.val,t.val,d,e⟫
  let x : Term V := Bootstrapping.Semiterm.fvar 0
  let E : F V 0 := t ≐ x
  let E₀ : F V 1 := t.bShift ≐ Bootstrapping.Semiterm.bvar 0
  let I : F V 1 := G ⭤ E₀
  let R := A.subst ![t]
  let M := G ➝ A
  have et : argT.eval u = t.val := by simp [argT,u]
  have eg : argG.eval u = G.val := by simp [argG,u]
  have ea : argA.eval u = A.val := by simp [argA,u]
  have ee : argFun.eval u = e := by simp [argFun,u]
  have hW : IsSemiformula ℒₒᵣ 1 I.val := I.isSemiformula_one
  have eqB : eqBoundP.eval u = E₀.val := by
    unfold eqBoundP
    rw [rawEqP_exact,et,bound0_eval,←htb]
    rfl
  have eqE : eqEigenP.eval u = E.val := by
    unfold eqEigenP
    rw [rawEqP_exact,et,eigen_eval]
    rfl
  have gF : openGuardP.eval u = G.free.val := by
    unfold openGuardP
    rw [Program.eval_call,eg,freeP_exact G.isSemiformula_one]
    rfl
  have aF : openPayloadP.eval u = A.free.val := by
    unfold openPayloadP
    rw [Program.eval_call,ea,freeP_exact A.isSemiformula_one]
    rfl
  have ei : iffMatP.eval u = I.val := by
    unfold iffMatP
    simp only [bin,Program.eval_pair,Program.eval_plus,Program.eval_one,Program.eval_constant,
      Nat.cast_ofNat]
    rw [impP_eval,impP_eval,eg,eqB]
    · rfl
    · rw [eqB]; exact E₀.isSemiformula.isUFormula
    · rw [eg]; exact G.isSemiformula.isUFormula
  have iL : openEqImpP.eval u = (G.free ➝ E).val := by
    unfold openEqImpP
    rw [impP_eval,gF,eqE]
    · rfl
    · rw [gF]; exact G.free.isSemiformula.isUFormula
  have iR : openEqRevP.eval u = (E ➝ G.free).val := by
    unfold openEqRevP
    rw [impP_eval,gF,eqE]
    · rfl
    · rw [eqE]; exact E.isSemiformula.isUFormula
  have iS : (I.subst ![x]).val = ((G.free ➝ E) ⋏ (E ➝ G.free)).val := by
    simp [I,E₀,E,x,Bootstrapping.iff,Bootstrapping.Semiformula.free,hG]
  have eSub : (subP eigenP iffMatP).eval u = (I.subst ![x]).val := by
    rw [subP_eval,eigen_eval,ei]
    · rfl
    · rw [eigen_eval]; exact x.isSemiterm
    · rw [ei]; exact hW
  have hElim := universalElimCode_ok (K:=(0:V)) hW x.isSemiterm
    (show (I.subst ![x]).val = substs1 ℒₒᵣ x.val I.val by rfl) he
  have hI : Proof 0 (openIffProofP.eval u) ((G.free ➝ E) ⋏ (E ➝ G.free)).val := by
    rw [←iS]
    unfold openIffProofP universalElimCode at *
    simp only [Program.eval_call,Program.eval_pair,ee,ei,eigen_eval,eSub]
    exact hElim
  have hTo : Proof 0 (openToEqP.eval u) (G.free ➝ E).val := by
    simp only [openToEqP,Program.eval_call,Program.eval_pair,iL,iR]
    exact conjLeftP_checked (G.free ➝ E).isSemiformula (E ➝ G.free).isSemiformula hI
  have hA : IsSemiformula ℒₒᵣ 1 A.shift.val := A.shift.isSemiformula_one
  have eA : shiftFormulaP.eval A.val = A.shift.val :=
    shiftFormulaOut_exact A.val A.isSemiformula.isUFormula
  have eR : rhsP.eval u = R.val := by
    unfold rhsP
    rw [subP_eval,et,ea]
    · rfl
    · rw [et]; exact t.isSemiterm
    · rw [ea]; exact A.isSemiformula_one
  have eShiftR : shiftFormulaP.eval (rhsP.eval u) = R.shift.val := by
    rw [eR]
    exact shiftFormulaOut_exact R.val R.isSemiformula.isUFormula
  have ef : (A.shift.subst ![t]).val = R.shift.val := by
    simp [R,Bootstrapping.Semiformula.shift_substs,hts]
  have hT := fullEqualityTransportP_checked hA t.isSemiterm x.isSemiterm
  have hTrans : (𝗣𝗔 : ArithmeticTheory).DerivationOf (termTransportP.eval u)
      (insert (neg ℒₒᵣ E.val) (insert (neg ℒₒᵣ R.shift.val) ({A.free.val}:V))) := by
    simp only [termTransportP,Program.eval_call,Program.eval_pair,ea,eA,et,eigen_eval]
    have E₁ : substs1 ℒₒᵣ t.val A.shift.val = R.shift.val := ef
    have E₂ : substs1 ℒₒᵣ x.val A.shift.val = A.free.val := rfl
    rw [E₁,E₂] at hT
    exact hT
  have HH := guardTransportP_checked R.shift.isSemiformula G.free.isSemiformula E.isSemiformula
    A.free.isSemiformula hTo hTrans
  have hBody : Proof 0 (reverseBodyP.eval u) (neg ℒₒᵣ R.shift.val ^⋎ M.free.val) := by
    rw [imp_free]
    simp only [reverseBodyP,Program.eval_call,Program.eval_pair,eShiftR,gF,eqE,aF]
    exact HH
  have eInner : innerP.eval u = M.val := innerP_eval G A t d e
  change Proof 0 (reverseP.eval u) (neg ℒₒᵣ R.val ^⋎ (∀' M).val)
  have evalRev : reverseP.eval u = nativeAllWithHypP.eval ⟪R.val,M.val,reverseBodyP.eval u⟫ := by
    simp only [reverseP,Program.eval_call,Program.eval_pair,eR,eInner]
  rw [evalRev]
  exact nativeAllWithHypP_ok R.isSemiformula M.isSemiformula_one hBody

def collapseP : Program :=
  .call conjPairP (.pair (impP lhsP rhsP) (.pair (impP rhsP lhsP) (.pair forwardP reverseP)))

theorem collapseP_primrec : Primrec (Native.run collapseP) := Native.run_primrec _

theorem collapseP_checked (G A : F V 1) (t : Term V) (d e : V)
    (hG : G.shift = G) (hts : t.shift = t) (htb : t.bShift.val = t.val)
    (hd : Proof 0 d (G.subst ![t]).val)
    (he : Proof 0 e (∀' (G ⭤ (t.bShift ≐ Bootstrapping.Semiterm.bvar 0))).val) :
    Proof 0 (collapseP.eval ⟪G.val,A.val,t.val,d,e⟫)
      (Bootstrapping.iff ℒₒᵣ (∀' (G ➝ A)).val (A.subst ![t]).val) := by
  let u : V := ⟪G.val,A.val,t.val,d,e⟫
  let L := (∀' (G ➝ A)).val
  let R := (A.subst ![t]).val
  have eL : lhsP.eval u = L := by rw [lhsP,allP_eval,innerP_eval]; rfl
  have et : argT.eval u = t.val := by simp [argT,u]
  have ea : argA.eval u = A.val := by simp [argA,u]
  have eR : rhsP.eval u = R := by
    unfold rhsP
    rw [subP_eval,et,ea]
    · rfl
    · rw [et]; exact t.isSemiterm
    · rw [ea]; exact A.isSemiformula_one
  have hL : IsFormula ℒₒᵣ L := (∀' (G ➝ A)).isSemiformula
  have hR : IsFormula ℒₒᵣ R := (A.subst ![t]).isSemiformula
  have eq₁ : (impP lhsP rhsP).eval u = neg ℒₒᵣ L ^⋎ R := by
    rw [impP_eval,eL,eR]
    rw [eL]; exact hL.isUFormula
  have eq₂ : (impP rhsP lhsP).eval u = neg ℒₒᵣ R ^⋎ L := by
    rw [impP_eval,eL,eR]
    rw [eR]; exact hR.isUFormula
  have fwd := forwardP_checked G A t d e hd
  have rev := reverseP_checked G A t d e hG hts htb he
  change Proof 0 (collapseP.eval u) (Bootstrapping.iff ℒₒᵣ L R)
  have evalBoth : collapseP.eval u = conjPairP.eval
      ⟪neg ℒₒᵣ L ^⋎ R,neg ℒₒᵣ R ^⋎ L,forwardP.eval u,reverseP.eval u⟫ := by
    simp only [collapseP,Program.eval_call,Program.eval_pair,eq₁,eq₂]
  rw [evalBoth]
  exact conjPairP_checked (by simp [hL,hR]) (by simp [hL,hR]) fwd rev

end
end PropSnd.NumeralRule.NativeOpaqueCollapse
