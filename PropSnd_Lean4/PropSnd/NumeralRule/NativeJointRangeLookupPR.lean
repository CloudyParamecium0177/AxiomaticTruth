import PropSnd.NumeralRule.PositiveHistoryD2LookupLogic
import PropSnd.NumeralRule.NativeTermFourSpecialize
import PropSnd.NumeralRule.FinitePAProofEmpty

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

open private andLookupQuoteBody pa_andLookupQuoteBody from PropSnd.NumeralRule.PositiveHistoryD2LookupLogic
open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport

def lookupTarget (m n s u : Tm V) : F V 0 :=
  openVectorAndGraph s m n ➝ openMatrixTest m ➝ openMatrixTest n ➝
    d3RangeNative s u ➝ openAndRangeLookup m n u

theorem lookupBody_instance (m n s u : Tm V) :
    (⌜andLookupQuoteBody⌝ : F V 4).subst ![u,s,n,m] = lookupTarget m n s u := by
  let W : Bootstrapping.SemitermVec V ℒₒᵣ 4 0 := ![u,s,n,m]
  change (⌜andLookupQuoteBody⌝ : F V 4).subst W = _
  unfold lookupTarget
  have eM : ((Bootstrapping.Semiterm.subst W.q.q)⨟ fun j => (⌜(![(#5 : ClosedSemiterm ℒₒᵣ 6), #1] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 6)) = ![m.bShift.bShift,#'1] := by
    funext j; fin_cases j <;> simp [W,Bootstrapping.SemitermVec.q]
  have eN : ((Bootstrapping.Semiterm.subst W.q.q)⨟ fun j => (⌜(![(#4 : ClosedSemiterm ℒₒᵣ 6), #0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 6)) = ![n.bShift.bShift,#'0] := by
    funext j; fin_cases j <;> simp [W,Bootstrapping.SemitermVec.q]
  have eG : ((Bootstrapping.Semiterm.subst W.q.q)⨟ fun j => (⌜(![(#2 : ClosedSemiterm ℒₒᵣ 6),#1,#0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 6)) = ![u.bShift.bShift,#'1,#'0] := by
    funext j; fin_cases j <;> simp [W,Bootstrapping.SemitermVec.q]
  have eP : ((Bootstrapping.Semiterm.subst W.q.q)⨟ fun j => (⌜(![(#1 : ClosedSemiterm ℒₒᵣ 6)] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 6)) = ![#'1] := by
    funext j; fin_cases j; simp [W,Bootstrapping.SemitermVec.q]
  have eQ : ((Bootstrapping.Semiterm.subst W.q.q)⨟ fun j => (⌜(![(#0 : ClosedSemiterm ℒₒᵣ 6)] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 6)) = ![#'0] := by
    funext j; fin_cases j; simp [W,Bootstrapping.SemitermVec.q]
  have eA : ((Bootstrapping.Semiterm.subst W)⨟ fun j => (⌜(![(#1 : ClosedSemiterm ℒₒᵣ 4), #3,#2] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![s,m,n] := by
    funext j; fin_cases j <;> simp [W]
  have eC : ((Bootstrapping.Semiterm.subst W)⨟ fun j => (⌜(![(#3 : ClosedSemiterm ℒₒᵣ 4)] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![m] := by
    funext j; fin_cases j; simp [W]
  have eD : ((Bootstrapping.Semiterm.subst W)⨟ fun j => (⌜(![(#2 : ClosedSemiterm ℒₒᵣ 4)] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![n] := by
    funext j; fin_cases j; simp [W]
  have eE : ((Bootstrapping.Semiterm.subst W)⨟ fun j => (⌜(![(#1 : ClosedSemiterm ℒₒᵣ 4),#0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![s,u] := by
    funext j; fin_cases j <;> simp [W]
  simp only [andLookupQuoteBody,openVectorAndGraph,openMatrixTest,d3RangeNative,openAndRangeLookup,
    openAndRangeBody,LCWQIsoGödelQuote.imply,LCWQIsoGödelQuote.ex,LCWQIsoGödelQuote.and,
    quoteSubst,Bootstrapping.Semiformula.substs_substs,Bootstrapping.Semiformula.substs_ex,
    Bootstrapping.Semiformula.substs_imp,Bootstrapping.Semiformula.substs_and,
    eA,eC,eD,eE,eM,eN,eG,eP,eQ]

private def andLookupSentence : Sentence ℒₒᵣ := ∀' ∀' ∀' ∀' andLookupQuoteBody
private def sourceFormulaNat : ℕ := ⌜andLookupSentence⌝
private def sourceProofNat : ℕ := ⌜pa_andLookupQuoteBody.get⌝
private theorem nativeLookup :
    Proof (V:=V) 0 (↑sourceProofNat : V) (↑sourceFormulaNat : V) := by
  have ep : (↑sourceProofNat : V) = (⌜pa_andLookupQuoteBody.get⌝ : V) :=
    coe_quote_proof_eq (V:=V) pa_andLookupQuoteBody.get
  have ef : (↑sourceFormulaNat : V) = (⌜andLookupSentence⌝ : V) :=
    FirstOrder.Sentence.coe_quote_eq_quote (V:=V) andLookupSentence
  rw [ep,ef,proof_empty]
  exact proof_of_quote_proof (V:=V) pa_andLookupQuoteBody.get

/-- Computes the PA proof certificate of the original range-lookup
formula, for arbitrary literal native terms, including live eigenvariables. -/
def andRangeLookupStateP : Program :=
  .call fourTermState (.pair (.pair (.constant sourceProofNat) (.constant sourceFormulaNat)) .arg)

theorem andRangeLookupStateP_primrec : Primrec (Native.run andRangeLookupStateP) := Native.run_primrec _

attribute [local irreducible] fourTermState sourceProofNat sourceFormulaNat in
theorem andRangeLookupStateP_checked (m n s u : Tm V) :
    let st := andRangeLookupStateP.eval ⟪u.val,s.val,n.val,m.val⟫
    π₂ st = (lookupTarget m n s u).val ∧ Proof 0 (π₁ st) (π₂ st) := by
  let B : F V 4 := ⌜andLookupQuoteBody⌝
  have eh : (↑sourceFormulaNat : V) = (∀' ∀' ∀' ∀' B : F V 0).val := by
    have e : (↑sourceFormulaNat : V) = (⌜andLookupSentence⌝ : V) :=
      by simpa only [sourceFormulaNat] using
        (FirstOrder.Sentence.coe_quote_eq_quote (V:=V) andLookupSentence)
    exact e.trans (by simp only [andLookupSentence,B,FirstOrder.Sentence.quote_eq,LCWQIsoGödelQuote.all])
  have H := fourTermState_checked B u s n m (eh ▸ nativeLookup (V:=V))
  rw [show B.subst ![u,s,n,m] = lookupTarget m n s u from lookupBody_instance m n s u,
    ←eh] at H
  simpa only [andRangeLookupStateP,Program.eval_call,Program.eval_pair,Program.eval_arg,
    Program.eval_constant] using H

end
end PropSnd.NumeralRule.NativeJointTerminal
