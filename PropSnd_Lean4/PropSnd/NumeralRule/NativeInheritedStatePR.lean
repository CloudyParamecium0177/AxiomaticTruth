import PropSnd.NumeralRule.NativeInheritedArithmetic
import PropSnd.NumeralRule.NativeTermFourSpecialize
import PropSnd.NumeralRule.PositiveHistoryOpenTerminalQuote
import PropSnd.NumeralRule.FinitePAProofEmpty
import Mathlib.Tactic.FinCases

namespace PropSnd.NumeralRule.NativeInheritedArithmetic
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Witness PositiveHistory
open NativeFixedNormalize FinitePAProof NativeProofTermSpecialize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
set_option maxHeartbeats 1250000
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (i : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ i
private abbrev T (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :=
  Bootstrapping.Term V ℒₒᵣ

def openInheritedTerminal (K p q a : T V) : F V 0 :=
  (openSentGuard p ⋏ openSentGuard q ⋏ openImpGraph a p q ⋏
    openVectorCheck K a) ➝ openTerminalAt K q p

def openInheritedRange (p u : T V) : F V 0 :=
  (openSentGuard p ⋏ ((⌜normalFormula Internal.inRange⌝ : F V 2).subst ![p,u])) ➝ (p ≐ u)

open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport

theorem inheritedTerminal_instance (K p q a : T V) :
    (⌜inheritedTerminalBody⌝ : F V 4).subst ![a,q,p,K] =
      openInheritedTerminal K p q a := by
  let v : Bootstrapping.SemitermVec V ℒₒᵣ 4 0 := ![a,q,p,K]
  have e0 : ((Bootstrapping.Semiterm.subst v)⨟ fun j => (⌜(![(#2 : ClosedSemiterm ℒₒᵣ 4)] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![p] := by
    funext j; fin_cases j; simp [v]
  have e1 : ((Bootstrapping.Semiterm.subst v)⨟ fun j => (⌜(![(#1 : ClosedSemiterm ℒₒᵣ 4)] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![q] := by
    funext j; fin_cases j; simp [v]
  have e2 : ((Bootstrapping.Semiterm.subst v)⨟ fun j => (⌜(![(#0 : ClosedSemiterm ℒₒᵣ 4),#2,#1] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![a,p,q] := by
    funext j; fin_cases j <;> simp [v]
  have e3 : ((Bootstrapping.Semiterm.subst v)⨟ fun j => (⌜(![(#3 : ClosedSemiterm ℒₒᵣ 4),#0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![K,a] := by
    funext j; fin_cases j <;> simp [v]
  have e4 : ((Bootstrapping.Semiterm.subst v)⨟ fun j => (⌜(![(#3 : ClosedSemiterm ℒₒᵣ 4),#1,#2] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![K,q,p] := by
    funext j; fin_cases j <;> simp [v]
  change (⌜inheritedTerminalBody⌝ : F V 4).subst v = _
  simp only [inheritedTerminalBody,LCWQIsoGödelQuote.imply,LCWQIsoGödelQuote.and,
    Bootstrapping.Semiformula.substs_and,
    quoteSubst,Bootstrapping.Semiformula.substs_imp,
    Bootstrapping.Semiformula.substs_substs,e0,e1,e2,e3,e4,
    openInheritedTerminal,openImpGraph,openSentGuard,openVectorCheck,openTerminalAt]

theorem inheritedRange_instance (p u : T V) :
    (⌜inheritedRangeBody⌝ : F V 2).subst ![u,p] =
      openInheritedRange p u := by
  let v : Bootstrapping.SemitermVec V ℒₒᵣ 2 0 := ![u,p]
  have ep : ((Bootstrapping.Semiterm.subst v)⨟ fun j => (⌜(![(#1 : ClosedSemiterm ℒₒᵣ 2)] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 2)) = ![p] := by
    funext j; fin_cases j; simp [v]
  have eR : ((Bootstrapping.Semiterm.subst v)⨟ fun j => (⌜(![(#1 : ClosedSemiterm ℒₒᵣ 2),#0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 2)) = ![p,u] := by
    funext j; fin_cases j <;> simp [v]
  change (⌜inheritedRangeBody⌝ : F V 2).subst v = _
  simp only [inheritedRangeBody,LCWQIsoGödelQuote.imply,LCWQIsoGödelQuote.and,
    quoteSubst,Bootstrapping.Semiformula.substs_imp,Bootstrapping.Semiformula.substs_and,
    Bootstrapping.Semiformula.substs_substs,ep,eR,openInheritedRange,openSentGuard]
  simp [v]


private def TerminalSource : ℕ := ⌜inheritedTerminalSentence⌝
private def TerminalProof : ℕ := ⌜paInheritedTerminal.get⌝
private theorem TerminalQuoted :
    Proof (V:=V) 0 (↑TerminalProof : V) (↑TerminalSource : V) := by
  have ep : (↑TerminalProof : V) = (⌜paInheritedTerminal.get⌝ : V) :=
    coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ) paInheritedTerminal.get
  have ef : (↑TerminalSource : V) = (⌜inheritedTerminalSentence⌝ : V) :=
    FirstOrder.Sentence.coe_quote_eq_quote (V:=V) inheritedTerminalSentence
  rw [ep,ef,proof_empty]
  exact proof_of_quote_proof (V:=V) paInheritedTerminal.get

private theorem TerminalSource_eq :
    (↑TerminalSource : V) = (∀' ∀' ∀' ∀' (⌜inheritedTerminalBody⌝ : F V 4) : F V 0).val := by
  have e : (↑TerminalSource : V) = (⌜inheritedTerminalSentence⌝ : V) :=
    FirstOrder.Sentence.coe_quote_eq_quote (V:=V) inheritedTerminalSentence
  exact e.trans (by simp only [inheritedTerminalSentence,FirstOrder.Sentence.quote_eq,LCWQIsoGödelQuote.all])

private def RangeSource : ℕ := ⌜inheritedRangeSentence⌝
private def RangeProof : ℕ := ⌜paInheritedRange.get⌝
private theorem RangeQuoted :
    Proof (V:=V) 0 (↑RangeProof : V) (↑RangeSource : V) := by
  have ep : (↑RangeProof : V) = (⌜paInheritedRange.get⌝ : V) :=
    coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ) paInheritedRange.get
  have ef : (↑RangeSource : V) = (⌜inheritedRangeSentence⌝ : V) :=
    FirstOrder.Sentence.coe_quote_eq_quote (V:=V) inheritedRangeSentence
  rw [ep,ef,proof_empty]
  exact proof_of_quote_proof (V:=V) paInheritedRange.get

private theorem RangeSource_eq :
    (↑RangeSource : V) = (∀' ∀' (⌜inheritedRangeBody⌝ : F V 2) : F V 0).val := by
  have e : (↑RangeSource : V) = (⌜inheritedRangeSentence⌝ : V) :=
    FirstOrder.Sentence.coe_quote_eq_quote (V:=V) inheritedRangeSentence
  exact e.trans (by simp only [inheritedRangeSentence,FirstOrder.Sentence.quote_eq,LCWQIsoGödelQuote.all])


def inheritedTerminalStateP : Program :=
  .call fourTermState (.pair (.pair (.constant TerminalProof) (.constant TerminalSource)) .arg)

attribute [local irreducible] fourTermState TerminalProof TerminalSource in
theorem inheritedTerminalStateP_checked (K p q a : T V) :
    let s := inheritedTerminalStateP.eval ⟪a.val,q.val,p.val,K.val⟫
    π₂ s = (openInheritedTerminal K p q a).val ∧ Proof 0 (π₁ s) (π₂ s) := by
  have H := fourTermState_checked (⌜inheritedTerminalBody⌝ : F V 4)
    a q p K (TerminalSource_eq (V:=V) ▸ TerminalQuoted (V:=V))
  rw [inheritedTerminal_instance, ← TerminalSource_eq (V:=V)] at H
  simpa only [inheritedTerminalStateP,Program.eval_call,Program.eval_pair,
    Program.eval_arg,Program.eval_constant] using H

def inheritedRangeStateP : Program :=
  let r := Program.call specializeTermState (.pair
    (.pair (.constant RangeProof) (.constant RangeSource)) (.snd .arg))
  .call specializeTermState (.pair r (.fst .arg))

private theorem localTypedState {K d : V} (m : F V 1) (t : T V)
    (hd : Proof K d (∀' m : F V 0).val) :
    let s := specializeTermState.eval ⟪⟪d,(∀' m : F V 0).val⟫,t.val⟫
    π₂ s = (m.subst ![t]).val ∧ Proof K (π₁ s) (π₂ s) := by
  simpa only [Bootstrapping.Semiformula.val_all] using
    (specializeTermState_checked m.isSemiformula_one (by simp) hd)

open private bShift_closed from PropSnd.NumeralRule.NativeOpenFormulaProgram in
attribute [local irreducible] specializeTermState RangeProof RangeSource in
theorem inheritedRangeStateP_checked (p u : T V) :
    let s := inheritedRangeStateP.eval ⟪u.val,p.val⟫
    π₂ s = (openInheritedRange p u).val ∧ Proof 0 (π₁ s) (π₂ s) := by
  let B : F V 2 := ⌜inheritedRangeBody⌝
  let B₁ : F V 1 := B.subst (Bootstrapping.SemitermVec.q (![p] : Bootstrapping.SemitermVec V ℒₒᵣ 1 0))
  let r := specializeTermState.eval ⟪⟪(↑RangeProof : V),(↑RangeSource : V)⟫,p.val⟫
  have e1 : (∀' B : F V 1).subst ![p] = ∀' B₁ := by simp [B₁]
  have h1 := localTypedState (∀' B) p (RangeSource_eq (V:=V) ▸ RangeQuoted (V:=V))
  rw [e1, ← RangeSource_eq (V:=V)] at h1
  have h1' : Proof 0 (π₁ r) (∀' B₁ : F V 0).val := h1.1 ▸ h1.2
  have er : (⟪π₁ r,(∀' B₁ : F V 0).val⟫ : V) = r := by rw [←h1.1]; exact pair_unpair _
  have h2 := localTypedState B₁ u h1'
  rw [er] at h2
  have em : B₁.subst ![u] = B.subst ![u,p] := by
    simp [B₁,Bootstrapping.Semiformula.substs_substs,Bootstrapping.SemitermVec.q,
      Matrix.vecHead,Matrix.vecTail,Fin.succ]
  rw [em,inheritedRange_instance] at h2
  simpa [inheritedRangeStateP,r] using h2

end
end PropSnd.NumeralRule.NativeInheritedArithmetic
