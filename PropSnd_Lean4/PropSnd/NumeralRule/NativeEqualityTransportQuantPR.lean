import PropSnd.NumeralRule.NativeEqualityTransportBoolPR
import PropSnd.NumeralRule.NativeOpenFormulaProgram

namespace PropSnd.NumeralRule.NativeEqualityTransportBoolPR
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.NumeralRule.FinitePAProof
open NativeShiftProgram NativeOpen
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne

private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private def C (h p q : V) : V := insert h (insert p ({q}:V))
private def tag (i : Nat) (s x : Program) : Program := .plus (.pair s (.pair (.constant i) x)) .one
private def qn (i : Nat) (p : Program) : Program := .plus (.pair (.constant i) p) .one
private def fzero : Program := .plus (.pair .one .zero) .one

/-- Universal transport node over the same native checker. The child
sequent must satisfy the *actual shifted-eigenvariable* contract. -/
def allTransportP : Program :=
  let h := Program.fst .arg
  let p := Program.fst (.snd .arg)
  let q := Program.fst (.snd (.snd .arg))
  let d := Program.snd (.snd (.snd .arg))
  let np := Program.call nativeNegProgram p
  let Γ := Program.ins h (.ins (qn 7 np) (.ins (qn 6 q) .zero))
  let J := Program.ins (.call freeP q) (.call shiftSetP Γ)
  let M := Program.call shiftFormulaP np
  let W := Program.ins (.call freeP np) J
  let vp := tag 6 W d
  let ep := tag 5 J (.pair M (.pair fzero vp))
  tag 4 Γ (.pair q ep)

theorem allTransportP_primrec : Primrec (Native.run allTransportP) := Native.run_primrec _

private theorem free_neg {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) :
    free ℒₒᵣ (neg ℒₒᵣ p) = neg ℒₒᵣ (free ℒₒᵣ p) := by
  unfold free substs1
  rw [shift_neg hp,substs_neg hp.shift (by simp : IsSemitermVec ℒₒᵣ (1:V) 0 (?[ (^&0 : V)]))]

private def allTransport (h p q d : V) : V :=
  let np := neg ℒₒᵣ p
  let Γ := C h (^∃ np) (^∀ q)
  let J := insert (free ℒₒᵣ q) (setShift ℒₒᵣ Γ)
  let vp := Bootstrapping.wkRule (insert (free ℒₒᵣ np) J) d
  let ep := Bootstrapping.exIntro J (shift ℒₒᵣ np) (^&0) vp
  Bootstrapping.allIntro Γ q ep

set_option maxHeartbeats 1400000 in
theorem allTransportP_checked {h p q d : V}
    (hh : IsFormula ℒₒᵣ h) (hp : IsSemiformula ℒₒᵣ 1 p) (hq : IsSemiformula ℒₒᵣ 1 q)
    (hd : PA.DerivationOf d (C (shift ℒₒᵣ h) (neg ℒₒᵣ (free ℒₒᵣ p)) (free ℒₒᵣ q))) :
    PA.DerivationOf (allTransportP.eval ⟪h,p,q,d⟫) (C h (neg ℒₒᵣ (^∀ p)) (^∀ q)) := by
  let np := neg ℒₒᵣ p
  let Γ := C h (^∃ np) (^∀ q)
  let J := insert (free ℒₒᵣ q) (setShift ℒₒᵣ Γ)
  let W := insert (free ℒₒᵣ np) J
  have hn : IsSemiformula ℒₒᵣ 1 np := hp.neg
  have hΓ : IsFormulaSet ℒₒᵣ Γ := by simp [Γ,C,hh,hn,hq]
  have hJ : IsFormulaSet ℒₒᵣ J := by simp [J,hΓ,hq]
  have hW : IsFormulaSet ℒₒᵣ W := by simp [W,hJ,hn]
  have hm (v : V) (hv : v ∈ Γ) : shift ℒₒᵣ v ∈ J := by
    have H : shift ℒₒᵣ v ∈ setShift ℒₒᵣ Γ := (mem_setShift_iff (L:=ℒₒᵣ)).mpr ⟨v,hv,rfl⟩
    simp [J,H]
  have hH : shift ℒₒᵣ h ∈ J := hm _ (by simp [Γ,C])
  have hNeg : (^∃ (shift ℒₒᵣ np)) ∈ J := by
    rw [←shift_ex hn.isUFormula]
    exact hm _ (by simp [Γ,C])
  have hsub : C (shift ℒₒᵣ h) (neg ℒₒᵣ (free ℒₒᵣ p)) (free ℒₒᵣ q) ⊆ W := by
    intro x hx
    simp [C] at hx
    rcases hx with rfl | rfl | rfl
    · simp [W,hH]
    · simp [W,np,free_neg hp]
    · simp [W,J]
  let vp := Bootstrapping.wkRule W d
  have hvp : PA.DerivationOf vp W := ⟨by simp [vp],Theory.Derivation.wkRule hW hsub hd⟩
  let ep := Bootstrapping.exIntro J (shift ℒₒᵣ np) (^&0) vp
  have hep : PA.DerivationOf ep J :=
    ⟨by simp [ep],Theory.Derivation.exIntro hNeg (by simp) hvp⟩
  have H : PA.DerivationOf (allTransport h p q d) Γ :=
    ⟨by simp [allTransport,Γ,np],Theory.Derivation.allIntro (by simp [C]) hep⟩
  have en : nativeNegProgram.eval p = np := nativeNegCode_exact hp.isUFormula
  have es : shiftFormulaP.eval np = shift ℒₒᵣ np := shiftFormulaOut_exact np hn.isUFormula
  have ef : freeP.eval np = free ℒₒᵣ np := freeP_exact hn
  have eg : freeP.eval q = free ℒₒᵣ q := freeP_exact hq
  have eΓ : shiftSetP.eval Γ = setShift ℒₒᵣ Γ := shiftSetP_exact Γ hΓ
  simp only [Γ,C,qqAll,qqEx,np,singleton_eq_insert,emptyset_def] at eΓ
  rw [neg_all hp.isUFormula]
  simpa [allTransportP,allTransport,tag,qn,fzero,qqAll,qqEx,qqFvar,Γ,C,np,en,es,ef,eg,eΓ,
    Bootstrapping.wkRule,Bootstrapping.exIntro,Bootstrapping.allIntro,singleton_eq_insert,emptyset_def] using H

private theorem C_swap (h x y : V) : C h x y = C h y x :=
  mem_ext (by intro a; simp [C]; tauto)

/-- Use duality on the actual shifted child sequent. Its complementarity
does not introduce another semantic assumption. -/
def exTransportP : Program :=
  let h := Program.fst .arg
  let p := Program.fst (.snd .arg)
  let q := Program.fst (.snd (.snd .arg))
  let d := Program.snd (.snd (.snd .arg))
  .call allTransportP (.pair h (.pair (.call nativeNegProgram q) (.pair (.call nativeNegProgram p) d)))

theorem exTransportP_primrec : Primrec (Native.run exTransportP) := Native.run_primrec _

set_option maxHeartbeats 800000 in
theorem exTransportP_checked {h p q d : V}
    (hh : IsFormula ℒₒᵣ h) (hp : IsSemiformula ℒₒᵣ 1 p) (hq : IsSemiformula ℒₒᵣ 1 q)
    (hd : PA.DerivationOf d (C (shift ℒₒᵣ h) (neg ℒₒᵣ (free ℒₒᵣ p)) (free ℒₒᵣ q))) :
    PA.DerivationOf (exTransportP.eval ⟪h,p,q,d⟫) (C h (neg ℒₒᵣ (^∃ p)) (^∃ q)) := by
  have hd' : PA.DerivationOf d (C (shift ℒₒᵣ h)
      (neg ℒₒᵣ (free ℒₒᵣ (neg ℒₒᵣ q))) (free ℒₒᵣ (neg ℒₒᵣ p))) := by
    rw [free_neg hq, hq.free.isUFormula.neg_neg, free_neg hp,C_swap]
    exact hd
  have H := allTransportP_checked hh hq.neg hp.neg hd'
  rw [neg_all hq.neg.isUFormula,hq.isUFormula.neg_neg,C_swap h,
    ←neg_ex hp.isUFormula] at H
  have en : nativeNegProgram.eval p = neg ℒₒᵣ p := nativeNegCode_exact hp.isUFormula
  have em : nativeNegProgram.eval q = neg ℒₒᵣ q := nativeNegCode_exact hq.isUFormula
  simpa only [exTransportP,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,pi₁_pair,pi₂_pair,en,em] using H

end
end PropSnd.NumeralRule.NativeEqualityTransportBoolPR
