import PropSnd.NumeralRule.PositiveHistoryD2JointTerminal
import PropSnd.NumeralRule.FinitePAProofEmpty
import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.NativeTermFiveSpecialize

namespace PropSnd.NumeralRule.NativeProofTermSpecialize
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic NativeOpen FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev T (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :=
  Bootstrapping.Term V ℒₒᵣ

/-- Input ⟪⟪d,∀⁶ B⟫,t0,t1,t2,t3,t4,t5⟫. The six terms may contain
genuinely free names; none is reified by its numeric value. -/
def sixTermState : Program :=
  let s := Program.fst .arg
  let t := Program.snd .arg
  let t₀ := Program.fst t
  let t₁ := Program.fst (.snd t)
  let t₂ := Program.fst (.snd (.snd t))
  let t₃ := Program.fst (.snd (.snd (.snd t)))
  let t₄ := Program.fst (.snd (.snd (.snd (.snd t))))
  let t₅ := Program.snd (.snd (.snd (.snd (.snd t))))
  let r := Program.call specializeTermState (.pair s t₅)
  .call fiveTermState (.pair r (.pair t₀ (.pair t₁ (.pair t₂ (.pair t₃ t₄)))))

theorem sixTermState_primrec : Primrec (Native.run sixTermState) := Native.run_primrec _

open private typedState from PropSnd.NumeralRule.NativeTermFourSpecialize
open private bShift_closed from PropSnd.NumeralRule.NativeOpenFormulaProgram

set_option maxHeartbeats 950000 in
attribute [local irreducible] specializeTermState fiveTermState in
theorem sixTermState_checked {K d : V} (B : F V 6) (t₀ t₁ t₂ t₃ t₄ t₅ : T V)
    (hd : Proof K d (∀' ∀' ∀' ∀' ∀' ∀' B : F V 0).val) :
    let s := sixTermState.eval
      ⟪⟪d,(∀' ∀' ∀' ∀' ∀' ∀' B : F V 0).val⟫,t₀.val,t₁.val,t₂.val,t₃.val,t₄.val,t₅.val⟫
    π₂ s = (B.subst ![t₀,t₁,t₂,t₃,t₄,t₅]).val ∧ Proof K (π₁ s) (π₂ s) := by
  let m : F V 1 := ∀' ∀' ∀' ∀' ∀' B
  let u : Bootstrapping.SemitermVec V ℒₒᵣ 1 0 := ![t₅]
  let v := Bootstrapping.SemitermVec.q (Bootstrapping.SemitermVec.q
      (Bootstrapping.SemitermVec.q (Bootstrapping.SemitermVec.q (Bootstrapping.SemitermVec.q u))))
  let A : F V 5 := B.subst v
  let r := specializeTermState.eval ⟪⟪d,(∀' m : F V 0).val⟫,t₅.val⟫
  have h₅ := typedState m t₅ hd
  change π₂ r = (m.subst ![t₅]).val ∧ Proof K (π₁ r) (π₂ r) at h₅
  have ea : m.subst ![t₅] = ∀' ∀' ∀' ∀' ∀' A := by simp [m,A,v,u]
  rw [ea] at h₅
  have hr : (⟪π₁ r,(∀' ∀' ∀' ∀' ∀' A : F V 0).val⟫ : V) = r := by rw [←h₅.1]; simp
  have h := fiveTermState_checked A t₀ t₁ t₂ t₃ t₄ (h₅.1 ▸ h₅.2)
  rw [hr] at h
  have eA : A.subst ![t₀,t₁,t₂,t₃,t₄] = B.subst ![t₀,t₁,t₂,t₃,t₄,t₅] := by
    simp only [A,Bootstrapping.Semiformula.substs_substs]
    congr 1
    funext k
    fin_cases k
    · simp [v,u,Bootstrapping.SemitermVec.q]
    · simp [v,u,Bootstrapping.SemitermVec.q]
    · simp [v,u,Bootstrapping.SemitermVec.q]
    · simp [v,u,Bootstrapping.SemitermVec.q]
    · simp [v,u,Bootstrapping.SemitermVec.q]
    · simp [v,u,Bootstrapping.SemitermVec.q]
      apply Bootstrapping.Semiterm.ext
      have et : termBShift ℒₒᵣ t₅.val = t₅.val := bShift_closed t₅.val t₅.isSemiterm
      simp [et,termSubst_eq_self t₅.isSemiterm (by simp)]
  rw [eA] at h
  simpa [sixTermState,r,m] using h

end
end PropSnd.NumeralRule.NativeProofTermSpecialize


namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeProofTermSpecialize PositiveHistory
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
set_option maxRecDepth 3500
set_option maxHeartbeats 1600000
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : Nat) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev Tm (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :=
  Bootstrapping.Term V ℒₒᵣ
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)

open private jointTerminalBody pa_jointTerminalBody from PropSnd.NumeralRule.PositiveHistoryD2JointTerminal
open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport

def jointTarget (K p q r m n : Tm V) : F V 0 :=
  openVectorAndGraph r p q ➝ openTerminalAt K p m ➝ openTerminalAt K q n ➝
    openJointTerminal K r m n

theorem jointBody_instance (K p q r m n : Tm V) :
    (⌜jointTerminalBody⌝ : F V 6).subst ![n,m,r,q,p,K] =
      jointTarget K p q r m n := by
  let W : Bootstrapping.SemitermVec V ℒₒᵣ 6 0 := ![n,m,r,q,p,K]
  change (⌜jointTerminalBody⌝ : F V 6).subst W = _
  unfold jointTarget
  have eJ : ((Bootstrapping.Semiterm.subst W)⨟ fun j => (⌜(![(#2 : ClosedSemiterm ℒₒᵣ 6), #4,#3] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 6)) = ![r,p,q] := by
    funext j; fin_cases j <;> simp [W]
  have eTp : ((Bootstrapping.Semiterm.subst W)⨟ fun j => (⌜(![(#5 : ClosedSemiterm ℒₒᵣ 6), #4,#1] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 6)) = ![K,p,m] := by
    funext j; fin_cases j <;> simp [W]
  have eTq : ((Bootstrapping.Semiterm.subst W)⨟ fun j => (⌜(![(#5 : ClosedSemiterm ℒₒᵣ 6), #3,#0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 6)) = ![K,q,n] := by
    funext j; fin_cases j <;> simp [W]
  have eO : ((Bootstrapping.Semiterm.subst W.q)⨟ fun j => (⌜(![(#0 : ClosedSemiterm ℒₒᵣ 7), #2,#1] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 7)) = ![#'0,m.bShift,n.bShift] := by
    funext j; fin_cases j <;> simp [W,Bootstrapping.SemitermVec.q]
  have eM : ((Bootstrapping.Semiterm.subst W.q)⨟ fun j => (⌜(![(#2 : ClosedSemiterm ℒₒᵣ 7)] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 7)) = ![m.bShift] := by
    funext j; fin_cases j; simp [W,Bootstrapping.SemitermVec.q]
  have eN : ((Bootstrapping.Semiterm.subst W.q)⨟ fun j => (⌜(![(#1 : ClosedSemiterm ℒₒᵣ 7)] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 7)) = ![n.bShift] := by
    funext j; fin_cases j; simp [W,Bootstrapping.SemitermVec.q]
  have eT : ((Bootstrapping.Semiterm.subst W.q)⨟ fun j => (⌜(![(#6 : ClosedSemiterm ℒₒᵣ 7), #3,#0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 7)) = ![K.bShift,r.bShift,#'0] := by
    funext j; fin_cases j <;> simp [W,Bootstrapping.SemitermVec.q]
  simp only [jointTerminalBody,openVectorAndGraph,openTerminalAt,openJointTerminal,
    openJointTerminalBody,LCWQIsoGödelQuote.imply,LCWQIsoGödelQuote.ex,LCWQIsoGödelQuote.and,
    quoteSubst,Bootstrapping.Semiformula.substs_substs,Bootstrapping.Semiformula.substs_ex,
    Bootstrapping.Semiformula.substs_imp,Bootstrapping.Semiformula.substs_and,
    eJ,eTp,eTq,eO,eM,eN,eT]


private def jointSentence : Sentence ℒₒᵣ := ∀' ∀' ∀' ∀' ∀' ∀' jointTerminalBody
private def sourceFormulaNat : ℕ := ⌜jointSentence⌝
private def sourceProofNat : ℕ := ⌜pa_jointTerminalBody.get⌝
private theorem nativeJoint :
    Proof (V:=V) 0 (↑sourceProofNat : V) (↑sourceFormulaNat : V) := by
  have ep : (↑sourceProofNat : V) = (⌜pa_jointTerminalBody.get⌝ : V) :=
    coe_quote_proof_eq (V:=V) pa_jointTerminalBody.get
  have ef : (↑sourceFormulaNat : V) = (⌜jointSentence⌝ : V) :=
    FirstOrder.Sentence.coe_quote_eq_quote (V:=V) jointSentence
  rw [ep,ef,proof_empty]
  exact proof_of_quote_proof (V:=V) pa_jointTerminalBody.get

/-- Computes the PA proof certificate of the original joint-terminal
formula, for arbitrary literal native terms, including live eigenvariables. -/
def jointTerminalStateP : Program :=
  .call sixTermState (.pair (.pair (.constant sourceProofNat) (.constant sourceFormulaNat)) .arg)

theorem jointTerminalStateP_primrec : Primrec (Native.run jointTerminalStateP) := Native.run_primrec _

attribute [local irreducible] sixTermState sourceProofNat sourceFormulaNat in
theorem jointTerminalStateP_checked (K p q r m n : Tm V) :
    let s := jointTerminalStateP.eval ⟪n.val,m.val,r.val,q.val,p.val,K.val⟫
    π₂ s = (jointTarget K p q r m n).val ∧ Proof 0 (π₁ s) (π₂ s) := by
  let B : F V 6 := ⌜jointTerminalBody⌝
  have eh : (↑sourceFormulaNat : V) = (∀' ∀' ∀' ∀' ∀' ∀' B : F V 0).val := by
    have e : (↑sourceFormulaNat : V) = (⌜jointSentence⌝ : V) :=
      by simpa only [sourceFormulaNat] using
        (FirstOrder.Sentence.coe_quote_eq_quote (V:=V) jointSentence)
    exact e.trans (by simp only [jointSentence,B,FirstOrder.Sentence.quote_eq,LCWQIsoGödelQuote.all])
  have H := sixTermState_checked B n m r q p K (eh ▸ nativeJoint (V:=V))
  rw [show B.subst ![n,m,r,q,p,K] = jointTarget K p q r m n from jointBody_instance K p q r m n,
    ←eh] at H
  simpa only [jointTerminalStateP,Program.eval_call,Program.eval_pair,Program.eval_arg,
    Program.eval_constant] using H

end
end PropSnd.NumeralRule.NativeJointTerminal
