import PropSnd.NumeralRule.NativeSixBinderSpecialize
import PropSnd.NumeralRule.NativeDeductiveLiteralBody
import PropSnd.NumeralRule.NativeDeductiveCheck

namespace PropSnd.NumeralRule.NativeD2Literal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open NativeDeductive (Form F Valid Plan seqP seq stack discharge discharge_ok seqP_ok)
open NamedEncode WitnessVectorBase
open NativeProofNumeralSpecialize (SNum)

open NativeProofNumeralSpecialize (binderFold binderFold_checked Prefix)
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)

def fixedInst (n : ℕ) (f : Sentence ℒₒᵣ) (h : PA ⊢ f) : Program :=
  .call (binderFold n) (.pair (.pair (.constant ⌜h.get⌝) (.constant ⌜f⌝)) .arg)

attribute [local irreducible] binderFold

private theorem fixed_checked {n : ℕ} (f : Sentence ℒₒᵣ) (h : PA ⊢ f)
    (v : V) (hf : Prefix n ((⌜f⌝ : ℕ) : V)) :
    Proof 0 (π₁ ((fixedInst n f h).eval v)) (π₂ ((fixedInst n f h).eval v)) := by
  have hp : Proof 0 ((⌜h.get⌝ : ℕ) : V) ((⌜f⌝ : ℕ) : V) := by
    rw [proof_empty,FirstOrder.Sentence.coe_quote_eq_quote (V:=V) f,coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ)]
    exact proof_of_quote_proof (V:=V) h.get
  simp only [fixedInst,Program.eval_call,Program.eval_pair,Program.eval_arg,Program.eval_constant]
  exact binderFold_checked _ _ _ _ _ hf hp

theorem fixed6 (A : Semisentence ℒₒᵣ 6) (h : PA ⊢ ∀' ∀' ∀' ∀' ∀' ∀' A) (a b c d e g : V) :
    let t := (fixedInst 6 (∀' ∀' ∀' ∀' ∀' ∀' A) h).eval ?[a,b,c,d,e,g]
    Proof 0 (π₁ t) (π₂ t) ∧ π₂ t = ((⌜A⌝ : F V 6).subst ![SNum g,SNum e,SNum d,SNum c,SNum b,SNum a]).val := by
  let f : Sentence ℒₒᵣ := ∀' ∀' ∀' ∀' ∀' ∀' A
  let u : F V 6 := ⌜A⌝
  have ef : ((⌜f⌝ : ℕ) : V) = (∀' ∀' ∀' ∀' ∀' ∀' u).val :=
    (FirstOrder.Sentence.coe_quote_eq_quote (V:=V) f).trans
      (by simp only [f,u,FirstOrder.Sentence.quote_eq,LCWQIsoGödelQuote.all])
  have hp : Prefix 6 ((⌜f⌝ : ℕ) : V) := by
    rw [ef]
    exact .succ (.succ (.succ (.succ (.succ (.succ (.zero u.isSemiformula.isUFormula))))))
  dsimp only
  refine ⟨fixed_checked f h ?[a,b,c,d,e,g] hp,?_⟩
  have H := NativeProofNumeralSpecialize.binderFold_six_target ((⌜h.get⌝ : ℕ) : V) a b c d e g u
  rw [←ef] at H
  simp only [fixedInst,Program.eval_call,Program.eval_pair,Program.eval_arg,Program.eval_constant]
  exact H
end
end PropSnd.NumeralRule.NativeD2Literal

