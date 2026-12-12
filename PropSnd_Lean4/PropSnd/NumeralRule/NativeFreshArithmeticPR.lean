import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.NativeTermFiveSpecialize
import PropSnd.NumeralRule.PositiveHistoryOpenTerminalQuote
import PropSnd.NumeralRule.FinitePAProofEmpty

namespace PropSnd.NumeralRule.NativeFreshArithmetic
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Witness PositiveHistory
open NativeFixedNormalize FinitePAProof NativeProofTermSpecialize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
set_option maxHeartbeats 850000

private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (i : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ i
private abbrev T (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :=
  Bootstrapping.Term V ℒₒᵣ

private abbrev IG := normalFormula vectorImpGraph
private abbrev SG := normalFormula PropSnd.Arithmetic.sentenceDef
private abbrev VG := normalFormula WitnessVectorBase.vectorNamedProvability
private abbrev NT := normalFormula (Internal.terminal WitnessVectorBase.vectorNamedProvability)

def conjTerminalBody : Semisentence ℒₒᵣ 5 :=
  “a m q p K. (!IG a p q ∧ !SG q ∧ !VG K a) → !NT K p m → !NT K q m”

def conjTerminalSentence : Sentence ℒₒᵣ := ∀' ∀' ∀' ∀' ∀' conjTerminalBody

open private pa_normalTerminalPostcompose from PropSnd.NumeralRule.PositiveHistoryOpenTerminalQuote in
theorem paConjTerminal : PA ⊢ conjTerminalSentence := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ h
  have H := models_of_provable h pa_normalTerminalPostcompose
  change Semiformula.Evalbm M ![] (∀' ∀' ∀' ∀' ∀' terminalPostcomposeBody) at H
  change Semiformula.Evalbm M ![] conjTerminalSentence
  simp only [conjTerminalSentence,conjTerminalBody,Semiformula.eval_all,
    LogicalConnective.HomClass.map_imply,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq] 
  simp only [terminalPostcomposeBody,Semiformula.eval_all,LogicalConnective.HomClass.map_imply] at H
  intro K p q m a hG
  exact H K p q m a hG.1 hG.2.1 hG.2.2

def sourceFormulaNat : Nat := ⌜conjTerminalSentence⌝
def sourceProofNat : Nat := ⌜paConjTerminal.get⌝

theorem sourceNative : Proof (V:=V) 0 (↑sourceProofNat : V) (↑sourceFormulaNat : V) := by
  have ep : (↑sourceProofNat : V) = (⌜paConjTerminal.get⌝ : V) :=
    coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ) paConjTerminal.get
  have ef : (↑sourceFormulaNat : V) = (⌜conjTerminalSentence⌝ : V) :=
    FirstOrder.Sentence.coe_quote_eq_quote (V:=V) conjTerminalSentence
  rw [ep,ef,proof_empty]
  exact proof_of_quote_proof (V:=V) paConjTerminal.get

def openConjGuard (K p q a : T V) : F V 0 :=
  openImpGraph a p q ⋏ openSentGuard q ⋏ openVectorCheck K a

def openConjPostcompose (K p q m a : T V) : F V 0 :=
  openConjGuard K p q a ➝ openTerminalAt K p m ➝ openTerminalAt K q m

open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport in
theorem conjTerminal_instance (K p q m a : T V) :
    (⌜conjTerminalBody⌝ : F V 5).subst ![a,m,q,p,K] =
      openConjPostcompose K p q m a := by
  let v : Bootstrapping.SemitermVec V ℒₒᵣ 5 0 := ![a,m,q,p,K]
  have eG : ((Bootstrapping.Semiterm.subst v)⨟ fun j => (⌜(![(#0 : ClosedSemiterm ℒₒᵣ 5),#3,#2] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 5)) = ![a,p,q] := by
    funext j; fin_cases j <;> simp [v]
  have eS : ((Bootstrapping.Semiterm.subst v)⨟ fun j => (⌜(![(#2 : ClosedSemiterm ℒₒᵣ 5)] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 5)) = ![q] := by
    funext j; fin_cases j; simp [v]
  have eV : ((Bootstrapping.Semiterm.subst v)⨟ fun j => (⌜(![(#4 : ClosedSemiterm ℒₒᵣ 5),#0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 5)) = ![K,a] := by
    funext j; fin_cases j <;> simp [v]
  have eP : ((Bootstrapping.Semiterm.subst v)⨟ fun j => (⌜(![(#4 : ClosedSemiterm ℒₒᵣ 5),#3,#1] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 5)) = ![K,p,m] := by
    funext j; fin_cases j <;> simp [v]
  have eQ : ((Bootstrapping.Semiterm.subst v)⨟ fun j => (⌜(![(#4 : ClosedSemiterm ℒₒᵣ 5),#2,#1] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 5)) = ![K,q,m] := by
    funext j; fin_cases j <;> simp [v]
  change (⌜conjTerminalBody⌝ : F V 5).subst v = _
  simp only [conjTerminalBody,LCWQIsoGödelQuote.imply,LCWQIsoGödelQuote.and,
    quoteSubst,Bootstrapping.Semiformula.substs_imp,Bootstrapping.Semiformula.substs_and,
    Bootstrapping.Semiformula.substs_substs,eG,eS,eV,eP,eQ,
    openConjPostcompose,openConjGuard,openImpGraph,openSentGuard,openVectorCheck,openTerminalAt]

/-- Input ⟪a,m,q,p,K⟫ as five literal native term codes, not values.
The output state holds the real ordinary proof and its exact conclusion. -/
def freshArithmeticStateP : Program :=
  .call fiveTermState (.pair (.pair (.constant sourceProofNat) (.constant sourceFormulaNat)) .arg)

theorem freshArithmeticStateP_primrec : Primrec (Native.run freshArithmeticStateP) :=
  Native.run_primrec _

attribute [local irreducible] fiveTermState sourceFormulaNat sourceProofNat in
theorem freshArithmeticStateP_checked (K p q m a : T V) :
    let s := freshArithmeticStateP.eval ⟪a.val,m.val,q.val,p.val,K.val⟫
    π₂ s = (openConjPostcompose K p q m a).val ∧ Proof 0 (π₁ s) (π₂ s) := by
  let B : F V 5 := ⌜conjTerminalBody⌝
  have eh : (↑sourceFormulaNat : V) = (∀' ∀' ∀' ∀' ∀' B : F V 0).val := by
    have e : (↑sourceFormulaNat : V) = (⌜conjTerminalSentence⌝ : V) := by
      simpa only [sourceFormulaNat] using (FirstOrder.Sentence.coe_quote_eq_quote (V:=V) conjTerminalSentence)
    refine e.trans ?_
    simp only [conjTerminalSentence,B,FirstOrder.Sentence.quote_eq,LCWQIsoGödelQuote.all]
  have hp : Proof 0 (↑sourceProofNat : V) (∀' ∀' ∀' ∀' ∀' B : F V 0).val := eh ▸ sourceNative
  have H := fiveTermState_checked B a m q p K hp
  have eB : B.subst ![a,m,q,p,K] = openConjPostcompose K p q m a :=
    conjTerminal_instance K p q m a
  rw [eB] at H
  simpa only [freshArithmeticStateP,Program.eval_call,Program.eval_pair,
    Program.eval_constant,Program.eval_arg,eh] using H

end
end PropSnd.NumeralRule.NativeFreshArithmetic
