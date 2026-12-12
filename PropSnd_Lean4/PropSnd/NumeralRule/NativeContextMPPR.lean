import PropSnd.NumeralRule.NativeModusPonensPR
import PropSnd.NumeralRule.FinitePAProofEmpty

/-! Primitive-recursive modus ponens with an actual preserved native
sequent context. This is the cut used by term congruence, not theorem-
only modus ponens after assuming a guard is globally true. -/
namespace PropSnd.NumeralRule.NativeContextMPPR
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)

private def tag (n : Nat) (s x : Program) : Program := .plus (.pair s (.pair (.constant n) x)) .one
private def plusNeg (x : Program) : Program := .call nativeNegProgram x
private def pOr (x y : Program) : Program := .plus (.pair (.constant 5) (.pair x y)) .one
private def pAnd (x y : Program) : Program := .plus (.pair (.constant 4) (.pair x y)) .one

/-- Inputs (p,q,context,major,minor), with q already in context.
The code performs one native cut and preserves all context members. -/
def contextMPP : Program :=
  let p := Program.fst .arg
  let q := Program.fst (.snd .arg)
  let S := Program.fst (.snd (.snd .arg))
  let d := Program.fst (.snd (.snd (.snd .arg)))
  let e := Program.snd (.snd (.snd (.snd .arg)))
  let C := pOr (plusNeg p) q
  let W := Program.ins (pAnd p (plusNeg q)) S
  let a := tag 6 (.ins C S) d
  let b := tag 6 (.ins p W) e
  let c := tag 0 (.ins (plusNeg q) W) q
  let r := tag 2 W (.pair p (.pair (plusNeg q) (.pair b c)))
  tag 8 S (.pair C (.pair a r))

theorem contextMPP_primrec : Primrec (Native.run contextMPP) := Native.run_primrec _

set_option maxHeartbeats 850000 in
theorem contextMPP_checked {p q S d e : V}
    (hp : IsFormula ℒₒᵣ p) (hq : IsFormula ℒₒᵣ q)
    (hS : IsFormulaSet ℒₒᵣ S) (hm : q∈S)
    (hd : PA.Derivation d) (hds : fstIdx d ⊆ insert (neg ℒₒᵣ p ^⋎ q) S)
    (he : PA.Derivation e) (hes : fstIdx e ⊆ insert p S) :
    PA.DerivationOf (contextMPP.eval ⟪p,q,S,d,e⟫) S := by
  let C := neg ℒₒᵣ p ^⋎ q
  let W := insert (p ^⋏ neg ℒₒᵣ q) S
  have nc : neg ℒₒᵣ C = p ^⋏ neg ℒₒᵣ q := by
    rw [neg_or hp.neg.isUFormula hq.isUFormula,hp.isUFormula.neg_neg]
  have hc : IsFormula ℒₒᵣ C := by simp [C,hp,hq]
  have hw : IsFormulaSet ℒₒᵣ W := by simp [W,hp,hq,hS]
  let a := Bootstrapping.wkRule (insert C S) d
  let b := Bootstrapping.wkRule (insert p W) e
  let c := Bootstrapping.axL (insert (neg ℒₒᵣ q) W) q
  let r := Bootstrapping.andIntro W p (neg ℒₒᵣ q) b c
  have ha : PA.DerivationOf a (insert C S) :=
    ⟨by simp [a],Theory.Derivation.wkRule (by simp [hS,hc]) hds ⟨rfl,hd⟩⟩
  have hb₀ : fstIdx e ⊆ insert p W := by
    intro v hv
    have h := hes hv
    simp [W] at h ⊢
    tauto
  have hb : PA.DerivationOf b (insert p W) :=
    ⟨by simp [b],Theory.Derivation.wkRule (by simp [hp,hw]) hb₀ ⟨rfl,he⟩⟩
  have hc' : PA.DerivationOf c (insert (neg ℒₒᵣ q) W) :=
    ⟨by simp [c],Theory.Derivation.axL (by simp [hq,hw]) (by simp [W,hm]) (by simp)⟩
  have hr : PA.DerivationOf r W :=
    ⟨by simp [r],Theory.Derivation.andIntro (by simp [W]) hb hc'⟩
  have hr' : PA.DerivationOf r (insert (neg ℒₒᵣ C) S) := by rw [nc]; exact hr
  have H : PA.DerivationOf (Bootstrapping.cutRule S C a r) S :=
    ⟨by simp,Theory.Derivation.cutRule ha hr'⟩
  have ep : nativeNegProgram.eval p = neg ℒₒᵣ p := nativeNegCode_exact hp.isUFormula
  have eq : nativeNegProgram.eval q = neg ℒₒᵣ q := nativeNegCode_exact hq.isUFormula
  simpa [contextMPP,tag,pOr,pAnd,plusNeg,C,W,a,r,b,c,ep,eq,qqOr,qqAnd,
    Bootstrapping.cutRule,Bootstrapping.wkRule,Bootstrapping.andIntro,Bootstrapping.axL] using H

/-- Input (context, (major proof, major conclusion), minor proof).
Read the literal NNF implication from the major state, preserving
the context while updating the state to its checked consequent. -/
def contextApplyP : Program :=
  let Γ := Program.fst .arg
  let state := Program.fst (.snd .arg)
  let d := Program.fst state
  let e := Program.snd (.snd .arg)
  let s := Program.snd (.minus (.snd state) .one)
  let p := .call nativeNegProgram (.fst s)
  let q := Program.snd s
  .pair (.call contextMPP (.pair p (.pair q (.pair (.ins q Γ) (.pair d e))))) q

theorem contextApplyP_primrec : Primrec (Native.run contextApplyP) := Native.run_primrec _

theorem contextApplyP_exact (Γ p q d e : V) (hp : IsFormula ℒₒᵣ p) :
    contextApplyP.eval ⟪Γ,⟪d,neg ℒₒᵣ p ^⋎ q⟫,e⟫ =
      ⟪contextMPP.eval ⟪p,q,insert q Γ,d,e⟫,q⟫ := by
  have ep : nativeNegProgram.eval (neg ℒₒᵣ p) = p := by
    change nativeNegCode (neg ℒₒᵣ p) = p
    rw [nativeNegCode_exact hp.neg.isUFormula,hp.isUFormula.neg_neg]
  simp [contextApplyP,qqOr,ep]

/-- Major/minor can already use the guard; proof syntax of a context
is kept exactly rather than discharged implicitly. -/
theorem contextApplyP_checked {Γ p q d e : V}
    (hp : IsFormula ℒₒᵣ p) (hq : IsFormula ℒₒᵣ q)
    (hΓ : IsFormulaSet ℒₒᵣ Γ) (hd : PA.Derivation d)
    (hds : fstIdx d ⊆ insert (neg ℒₒᵣ p ^⋎ q) Γ)
    (he : PA.Derivation e) (hes : fstIdx e ⊆ insert p Γ) :
    let s := contextApplyP.eval ⟪Γ,⟪d,neg ℒₒᵣ p ^⋎ q⟫,e⟫
    π₂ s = q ∧ PA.DerivationOf (π₁ s) (insert q Γ) := by
  dsimp only
  rw [contextApplyP_exact Γ p q d e hp,pi₁_pair,pi₂_pair]
  refine ⟨rfl,?_⟩
  have hSub (a : V) : insert a Γ ⊆ insert a (insert q Γ) := by
    intro x hx
    simp at hx ⊢
    tauto
  exact contextMPP_checked hp hq (by simp [hq,hΓ]) (by simp) hd (fun _ hv => hSub _ (hds hv))
    he (fun _ hv => hSub _ (hes hv))

end
end PropSnd.NumeralRule.NativeContextMPPR
