import PropSnd.NumeralRule.NativeNegativeCoeffShape
import PropSnd.NumeralRule.NativeNegativeWireSeeds
import PropSnd.NumeralRule.NativeDeductionMonoSpecialize

namespace PropSnd.NumeralRule.NativeNegative
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeProofTermSpecialize NativeDeductionMonoSpecialize
open NativeDeductive (F Form SG nu)
open NativeD1Wire (negAtGraph)
open NativeD2Literal (numP numP_eval)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
open private constPair constPair_eq from PropSnd.NumeralRule.NativeNegativeWireSeeds
open private slots1 from PropSnd.NumeralRule.NativeDeductivePackShape
open private slots4 from PropSnd.NumeralRule.NativeD3Shape
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)

def twoCoeffs (B : Semisentence ℒₒᵣ 2) (h : PA ⊢ ∀' ∀' B) : Program :=
  .call specializeTwoP (.pair (constPair _ h) (.pair (numP (.fst .arg)) (numP (.snd .arg))))

attribute [local irreducible] constPair numP specializeTwoP in
theorem twoCoeffs_checked (B : Semisentence ℒₒᵣ 2) (h : PA ⊢ ∀' ∀' B) (i K : V) :
    let z := (twoCoeffs B h).eval ⟪i,K⟫
    Proof 0 (π₁ z) (π₂ z) ∧ π₂ z = ((⌜B⌝ : F V 2).subst ![nu (n:=0) K,nu i]).val := by
  let m : F V 2 := ⌜B⌝
  let f : Form V := ∀' ∀' m
  let d : V := ⌜h.get⌝
  have e : (⌜(∀' ∀' B : Sentence ℒₒᵣ)⌝ : V) = f.val := by
    simp only [f,m,FirstOrder.Sentence.quote_eq,LCWQIsoGödelQuote.all]
  have hd : Proof 0 d f.val := by
    rw [proof_empty,←e]
    exact proof_of_quote_proof (V:=V) (L:=ℒₒᵣ) h.get
  have hs := specializeTwoP_exact d m (nu i) (nu K) hd
  simp only [twoCoeffs,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,constPair_eq,e,numP_eval,pi₁_pair,pi₂_pair]
  exact ⟨hs.2,hs.1⟩

def oneCoeff (B : Semisentence ℒₒᵣ 1) (h : PA ⊢ ∀' B) : Program :=
  .call specializeTermState (.pair (constPair _ h) (numP .arg))

attribute [local irreducible] constPair numP specializeTermState in
theorem oneCoeff_checked (B : Semisentence ℒₒᵣ 1) (h : PA ⊢ ∀' B) (K : V) :
    let z := (oneCoeff B h).eval K
    Proof 0 (π₁ z) (π₂ z) ∧ π₂ z = ((⌜B⌝ : F V 1).subst ![nu (n:=0) K]).val := by
  let m : F V 1 := ⌜B⌝
  let f : Form V := ∀' m
  let d : V := ⌜h.get⌝
  have e : (⌜(∀' B : Sentence ℒₒᵣ)⌝ : V) = f.val := by
    simp only [f,m,FirstOrder.Sentence.quote_eq,LCWQIsoGödelQuote.all]
  have hd : Proof 0 d f.val := by
    rw [proof_empty,←e]
    exact proof_of_quote_proof (V:=V) (L:=ℒₒᵣ) h.get
  have hm : IsSemiformula ℒₒᵣ 1 m.val := by exact_mod_cast m.isSemiformula
  have ht : IsTerm ℒₒᵣ (nu (n:=0) K).val := by exact_mod_cast (nu (n:=0) K).isSemiterm
  have hs := specializeTermState_checked hm ht hd
  simp only [oneCoeff,Program.eval_call,Program.eval_pair,Program.eval_arg,constPair_eq,e,numP_eval]
  exact ⟨hs.2,hs.1⟩

def zeroP : Program := .fst (oneCoeff initialMatrix paInitial)
def packP : Program := twoCoeffs packMatrix paPack

theorem zeroP_checked (K : V) : Proof 0 (zeroP.eval K) (statement 0 K).val := by
  have h := oneCoeff_checked initialMatrix paInitial K
  rw [zeroP,Program.eval_fst,←initial_exact,←h.2]
  exact h.1

theorem packP_checked (i K : V) :
    let s := packP.eval ⟪i,K⟫
    Proof 0 (π₁ s) (π₂ s) ∧ π₂ s = (Pat.out (sig i K) Pat.pack).val := by
  rw [←pack_exact]
  exact twoCoeffs_checked packMatrix paPack i K

/-- Reuse the literal two-guard prefix of this fixed tautology to compute
the recursively changing target. No rank predicate is substituted here. -/
def guardMatrix : Semisentence ℒₒᵣ 2 :=
  “K i. ∀ w q, !SG w → !negAtGraph q i K w → !SG w”

theorem paGuard : PA ⊢ ∀' ∀' guardMatrix := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] (∀' ∀' guardMatrix)
  simp [guardMatrix,readS,readN]

def guardP : Program := .snd (twoCoeffs guardMatrix paGuard)

theorem guardP_exact (i K : V) :
    guardP.eval ⟪i,K⟫ =
      (∀' ∀' ((⌜SG⌝ : F V 1).subst ![#'1] ➝ nHole i K ➝ (⌜SG⌝ : F V 1).subst ![#'1]) : Form V).val := by
  rw [guardP,Program.eval_snd,(twoCoeffs_checked guardMatrix paGuard i K).2]
  simp only [guardMatrix,LCWQIsoGödelQuote.imply,LCWQIsoGödelQuote.all,
    Bootstrapping.Semiformula.substs_imp,Bootstrapping.Semiformula.substs_all,slots1,slots4]
  simp [nHole,Bootstrapping.SemitermVec.q]

end
end PropSnd.NumeralRule.NativeNegative
