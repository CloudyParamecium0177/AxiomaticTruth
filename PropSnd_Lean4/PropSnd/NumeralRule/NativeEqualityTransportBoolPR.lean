import PropSnd.NumeralRule.FinitePAProofEmpty
import PropSnd.NumeralRule.NativeNegPR

/-! Literal Boolean nodes of equality replacement. Inputs are checked native
sequent derivations; output is an explicit native sequent proof code. -/
namespace PropSnd.NumeralRule.NativeEqualityTransportBoolPR
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.NumeralRule.FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)

private def S (h p q : V) : V := insert h (insert p ({q}:V))
private def tag (i : Nat) (s x : Program) : Program := .plus (.pair s (.pair (.constant i) x)) .one
private def por (x y : Program) : Program := .plus (.pair (.constant 5) (.pair x y)) .one
private def pand (x y : Program) : Program := .plus (.pair (.constant 4) (.pair x y)) .one
private def negP (x : Program) : Program := .call nativeNegProgram x

/-- Actual conjunction node. The shared assumption is the already
negated equality, so exchange among contexts never depends on equality
semantics. Input is the right-associated tuple h,p,q,r,s,dp,dq. -/
def andTransportP : Program :=
  let h := Program.fst .arg
  let p := Program.fst (.snd .arg)
  let q := Program.fst (.snd (.snd .arg))
  let r := Program.fst (.snd (.snd (.snd .arg)))
  let tail4 := Program.snd (.snd (.snd (.snd .arg)))
  let s := Program.fst tail4
  let dr := Program.fst (.snd tail4)
  let ds := Program.snd (.snd tail4)
  let np := negP p
  let nq := negP q
  let Γ := Program.ins h (.ins (por np nq) (.ins (pand r s) .zero))
  let lift := fun a d =>
    let C := Program.ins a Γ
    tag 3 C (.pair np (.pair nq (tag 6 (.ins np (.ins nq C)) d)))
  tag 2 Γ (.pair r (.pair s (.pair (lift r dr) (lift s ds))))

theorem andTransportP_primrec : Primrec (Native.run andTransportP) := Native.run_primrec _

private def andTransport (h np nq r s dr ds : V) : V :=
  let Γ := S h (np ^⋎ nq) (r ^⋏ s)
  let lift := fun a d =>
    let C := insert a Γ
    Bootstrapping.orIntro C np nq (Bootstrapping.wkRule (insert np (insert nq C)) d)
  Bootstrapping.andIntro Γ r s (lift r dr) (lift s ds)

private theorem andTransport_checked {h np nq r s dr ds : V}
    (hh : IsFormula ℒₒᵣ h) (hP : IsFormula ℒₒᵣ np) (hQ : IsFormula ℒₒᵣ nq)
    (hR : IsFormula ℒₒᵣ r) (hS : IsFormula ℒₒᵣ s)
    (dR : PA.DerivationOf dr (S h np r)) (dS : PA.DerivationOf ds (S h nq s)) :
    PA.DerivationOf (andTransport h np nq r s dr ds) (S h (np ^⋎ nq) (r ^⋏ s)) := by
  let Γ := S h (np ^⋎ nq) (r ^⋏ s)
  have hΓ : IsFormulaSet ℒₒᵣ Γ := by simp [Γ,S,hh,hP,hQ,hR,hS]
  have C (a e d : V) (ha : IsFormula ℒₒᵣ a) (he : e = np ∨ e = nq)
      (hd : PA.DerivationOf d (S h e a)) :
      PA.DerivationOf (Bootstrapping.orIntro (insert a Γ) np nq
        (Bootstrapping.wkRule (insert np (insert nq (insert a Γ))) d)) (insert a Γ) := by
    have hsub : S h e a ⊆ insert np (insert nq (insert a Γ)) := by
      intro v hv
      rcases he with rfl | rfl <;> simp [S,Γ] at hv ⊢ <;> tauto
    have hW : PA.DerivationOf (Bootstrapping.wkRule (insert np (insert nq (insert a Γ))) d)
        (insert np (insert nq (insert a Γ))) :=
      ⟨by simp, Theory.Derivation.wkRule (by simp [ha,hΓ,hP,hQ]) hsub hd⟩
    exact ⟨by simp, Theory.Derivation.orIntro (by simp [Γ,S]) hW⟩
  exact ⟨by simp [andTransport], Theory.Derivation.andIntro (by simp [S])
    (C r np dr hR (.inl rfl) dR) (C s nq ds hS (.inr rfl) dS)⟩

set_option maxHeartbeats 1400000 in
theorem andTransportP_checked {h p q r s dr ds : V}
    (hh : IsFormula ℒₒᵣ h) (hp : IsFormula ℒₒᵣ p) (hq : IsFormula ℒₒᵣ q)
    (hr : IsFormula ℒₒᵣ r) (hs : IsFormula ℒₒᵣ s)
    (dR : PA.DerivationOf dr (S h (neg ℒₒᵣ p) r))
    (dS : PA.DerivationOf ds (S h (neg ℒₒᵣ q) s)) :
    PA.DerivationOf (andTransportP.eval ⟪h,p,q,r,s,dr,ds⟫)
      (S h (neg ℒₒᵣ (p ^⋏ q)) (r ^⋏ s)) := by
  have ep : nativeNegProgram.eval p = neg ℒₒᵣ p := nativeNegCode_exact hp.isUFormula
  have eq : nativeNegProgram.eval q = neg ℒₒᵣ q := nativeNegCode_exact hq.isUFormula
  rw [neg_and hp.isUFormula hq.isUFormula]
  have he : andTransportP.eval ⟪h,p,q,r,s,dr,ds⟫ =
      andTransport h (neg ℒₒᵣ p) (neg ℒₒᵣ q) r s dr ds := by
    simp [andTransportP,andTransport,tag,por,pand,negP,ep,eq,S,qqOr,qqAnd,
      Bootstrapping.orIntro,Bootstrapping.wkRule,Bootstrapping.andIntro,
      singleton_eq_insert,emptyset_def]
  rw [he]
  exact andTransport_checked hh hp.neg hq.neg hr hs dR dS

private theorem S_swap (h x y : V) : S h x y = S h y x :=
  mem_ext (by intro a; simp [S]; tauto)

/-- Actual disjunction rule through conjunction on complementary
sequent members. No new proof object is needed for exchange. -/
def orTransportP : Program :=
  let h := Program.fst .arg
  let p := Program.fst (.snd .arg)
  let q := Program.fst (.snd (.snd .arg))
  let r := Program.fst (.snd (.snd (.snd .arg)))
  let tail4 := Program.snd (.snd (.snd (.snd .arg)))
  let s := Program.fst tail4
  let dr := Program.fst (.snd tail4)
  let ds := Program.snd (.snd tail4)
  .call andTransportP (.pair h (.pair (negP r) (.pair (negP s)
    (.pair (negP p) (.pair (negP q) (.pair dr ds))))))

theorem orTransportP_primrec : Primrec (Native.run orTransportP) := Native.run_primrec _

set_option maxHeartbeats 1200000 in
theorem orTransportP_checked {h p q r s dr ds : V}
    (hh : IsFormula ℒₒᵣ h) (hp : IsFormula ℒₒᵣ p) (hq : IsFormula ℒₒᵣ q)
    (hr : IsFormula ℒₒᵣ r) (hs : IsFormula ℒₒᵣ s)
    (dR : PA.DerivationOf dr (S h (neg ℒₒᵣ p) r))
    (dS : PA.DerivationOf ds (S h (neg ℒₒᵣ q) s)) :
    PA.DerivationOf (orTransportP.eval ⟪h,p,q,r,s,dr,ds⟫)
      (S h (neg ℒₒᵣ (p ^⋎ q)) (r ^⋎ s)) := by
  have dR' : PA.DerivationOf dr (S h (neg ℒₒᵣ (neg ℒₒᵣ r)) (neg ℒₒᵣ p)) := by
    rw [hr.isUFormula.neg_neg,S_swap]
    exact dR
  have dS' : PA.DerivationOf ds (S h (neg ℒₒᵣ (neg ℒₒᵣ s)) (neg ℒₒᵣ q)) := by
    rw [hs.isUFormula.neg_neg,S_swap]
    exact dS
  have H := andTransportP_checked hh hr.neg hs.neg hp.neg hq.neg dR' dS'
  rw [neg_and hr.neg.isUFormula hs.neg.isUFormula,hr.isUFormula.neg_neg,hs.isUFormula.neg_neg,
    S_swap h,←neg_or hp.isUFormula hq.isUFormula] at H
  have ep : nativeNegProgram.eval p = neg ℒₒᵣ p := nativeNegCode_exact hp.isUFormula
  have eq : nativeNegProgram.eval q = neg ℒₒᵣ q := nativeNegCode_exact hq.isUFormula
  have er : nativeNegProgram.eval r = neg ℒₒᵣ r := nativeNegCode_exact hr.isUFormula
  have es : nativeNegProgram.eval s = neg ℒₒᵣ s := nativeNegCode_exact hs.isUFormula
  simpa only [orTransportP,negP,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,pi₁_pair,pi₂_pair,ep,eq,er,es] using H

end
end PropSnd.NumeralRule.NativeEqualityTransportBoolPR
