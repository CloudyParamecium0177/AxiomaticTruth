import PropSnd.NumeralRule.PositiveHistoryOpenExistentialCongruence
import PropSnd.NumeralRule.PositiveHistoryTerminalArithmetic

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase
open NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance openTerminalQuoteDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)

def terminalPostcomposeBody : Semisentence ℒₒᵣ 5 :=
  “a m q p K. !(normalFormula vectorImpGraph) a p q → !(normalFormula sentenceDef) q →
    !(normalFormula vectorNamedProvability) K a →
    !(normalFormula (Internal.terminal vectorNamedProvability)) K p m →
    !(normalFormula (Internal.terminal vectorNamedProvability)) K q m”

private theorem pa_normalTerminalPostcompose :
    (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' ∀' terminalPostcomposeBody := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ h
  change Semiformula.Evalbm M ![] (∀' ∀' ∀' ∀' ∀' terminalPostcomposeBody)
  have hValid : Semiformula.Evalbm M ![] terminalPostcompose :=
    models_of_provable h pa_terminalPostcompose
  simpa [terminalPostcomposeBody,normalFormula_eval,terminalPostcompose] using hValid

/-- A real represented ordinary proof in the model, with arbitrary
internal terms substituted. In particular these terms may carry free
names: this is not restricted to internally ground numeral tuples. -/
theorem native_open_terminalPostcompose (K p q m a : Bootstrapping.Term V ℒₒᵣ) :
    𝓣open ⊢ ((⌜terminalPostcomposeBody⌝ :
      Bootstrapping.Semiformula V ℒₒᵣ 5).subst ![a,m,q,p,K]) := by
  let F : Bootstrapping.Semiformula V ℒₒᵣ 5 := ⌜terminalPostcomposeBody⌝
  have h : 𝓣open ⊢ (⌜∀' ∀' ∀' ∀' ∀' terminalPostcomposeBody⌝ : Bootstrapping.Formula V ℒₒᵣ) :=
    (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)).mpr
      ⟨⌜pa_normalTerminalPostcompose.get⌝,proof_of_quote_proof _⟩
  have h' : 𝓣open ⊢ ∀' ∀' ∀' ∀' ∀' F := by
    change 𝓣open ⊢ (⌜∀' ∀' ∀' ∀' ∀' terminalPostcomposeBody⌝ :
      Bootstrapping.Formula V ℒₒᵣ) at h
    simpa [F] using h
  have hx := TProof.specialize₄! h' m q p K
  have hy : 𝓣open ⊢ ∀' (F.subst ![#'0,m.bShift,q.bShift,p.bShift,K.bShift]) := by
    simpa [Bootstrapping.SemitermVec.q] using hx
  have hz := TProof.specialize! hy a
  simpa [F,Bootstrapping.Semiformula.substs_substs] using hz


def openImpGraph (a p q : Bootstrapping.Term V ℒₒᵣ) : Bootstrapping.Formula V ℒₒᵣ :=
  (⌜normalFormula vectorImpGraph⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst ![a,p,q]

def openSentGuard (q : Bootstrapping.Term V ℒₒᵣ) : Bootstrapping.Formula V ℒₒᵣ :=
  (⌜normalFormula sentenceDef⌝ : Bootstrapping.Semiformula V ℒₒᵣ 1).subst ![q]

def openVectorCheck (K a : Bootstrapping.Term V ℒₒᵣ) : Bootstrapping.Formula V ℒₒᵣ :=
  (⌜normalFormula vectorNamedProvability⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![K,a]

def openTerminalAt (K p m : Bootstrapping.Term V ℒₒᵣ) : Bootstrapping.Formula V ℒₒᵣ :=
  (⌜normalFormula (Internal.terminal vectorNamedProvability)⌝ :
    Bootstrapping.Semiformula V ℒₒᵣ 3).subst ![K,p,m]

open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport in
set_option maxHeartbeats 1000000 in
theorem native_open_terminalPostcompose_explicit (K p q m a : Bootstrapping.Term V ℒₒᵣ) :
    𝓣open ⊢ openImpGraph a p q ➝ openSentGuard q ➝ openVectorCheck K a ➝
      openTerminalAt K p m ➝ openTerminalAt K q m := by
  have hp := native_open_terminalPostcompose K p q m a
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
  change 𝓣open ⊢ (⌜terminalPostcomposeBody⌝ : Bootstrapping.Semiformula V ℒₒᵣ 5).subst v at hp
  unfold openImpGraph openSentGuard openVectorCheck openTerminalAt
  simpa only [terminalPostcomposeBody,LCWQIsoGödelQuote.imply,quoteSubst,
    Bootstrapping.Semiformula.substs_imp,Bootstrapping.Semiformula.substs_substs,
    eG,eS,eV,eP,eQ] using hp

end
end PropSnd.NumeralRule.PositiveHistory
