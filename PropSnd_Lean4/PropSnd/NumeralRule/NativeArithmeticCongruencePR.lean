import PropSnd.NumeralRule.NativeTermFourSpecialize
import PropSnd.NumeralRule.FinitePAProofEmpty
import Foundation.FirstOrder.Bootstrapping.Syntax.Proof.Coding

/-! Executable, literal arithmetic congruence templates at arbitrary
native terms. Fixed standard PA proofs are specialized by checked code. -/
namespace PropSnd.NumeralRule.NativeArithmeticCongruencePR
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic NativeProofTermSpecialize FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne

inductive Kind where
  | add | mul | eq | ne | lt | nlt

def matrix : Kind → Semisentence ℒₒᵣ 4
  | .add => “a b c d. a = b → c = d → a+c=b+d”
  | .mul => “a b c d. a = b → c = d → a*c=b*d”
  | .eq => “a b c d. a = b → c = d → a=c → b=d”
  | .ne => “a b c d. a = b → c = d → a≠c → b≠d”
  | .lt => “a b c d. a = b → c = d → a<c → b<d”
  | .nlt => “a b c d. a = b → c = d → a≮ c → b≮ d”

def closed (k : Kind) : Sentence ℒₒᵣ := ∀' ∀' ∀' ∀' matrix k

private theorem fixed (k : Kind) : (𝗣𝗔 : ArithmeticTheory) ⊢ closed k := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  cases k <;> simp [closed,matrix,models_iff] <;>
    (intros; subst_vars; first | assumption | simp)

def fixedProof (k : Kind) : Nat := ⌜(fixed k).get⌝
def fixedTarget (k : Kind) : Nat := ⌜closed k⌝

/-- Input is four native term codes, in argument order a,b,c,d.
Both output components are actual Foundation code of the checked
instance. -/
def arithmeticCongruenceState (k : Kind) : Program :=
  .call fourTermState (.pair (.pair (.constant (fixedProof k)) (.constant (fixedTarget k))) .arg)

theorem arithmeticCongruenceState_primrec (k : Kind) :
    Primrec (Native.run (arithmeticCongruenceState k)) := Native.run_primrec _

private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : Nat) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev T (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ

def instanceFormula (k : Kind) (a b c d : T V) : F V 0 :=
  let rel := (match k with
    | .add => a + c ≐ b + d
    | .mul => a * c ≐ b * d
    | .eq => (a ≐ c) ➝ (b ≐ d)
    | .ne => (a ≉ c) ➝ (b ≉ d)
    | .lt => (a <' c) ➝ (b <' d)
    | .nlt => (a ≮' c) ➝ (b ≮' d))
  (a ≐ b) ➝ (c ≐ d) ➝ rel

private theorem instanceFormula_exact (k : Kind) (a b c d : T V) :
    (⌜matrix k⌝ : F V 4).subst ![a,b,c,d] = instanceFormula k a b c d := by
  cases k <;> simp [matrix,instanceFormula]

private theorem target_exact (k : Kind) :
    (↑(fixedTarget k) : V) = (∀' ∀' ∀' ∀' (⌜matrix k⌝ : F V 4) : F V 0).val := by
  calc
    (↑(fixedTarget k) : V) = ⌜closed k⌝ := FirstOrder.Sentence.coe_quote_eq_quote _
    _ = _ := by simp [closed,FirstOrder.Sentence.quote_eq]

set_option allowUnsafeReducibility true
attribute [local irreducible] fixedProof fixedTarget matrix closed fourTermState Program.eval arithmeticCongruenceState
set_option maxRecDepth 2000 in
set_option maxHeartbeats 550000 in
theorem arithmeticCongruenceState_checked (k : Kind) (a b c d : T V) :
    let s := (arithmeticCongruenceState k).eval ⟪a.val,b.val,c.val,d.val⟫
    π₂ s = (instanceFormula k a b c d).val ∧ Proof 0 (π₁ s) (π₂ s) := by
  have hp : Proof 0 (↑(fixedProof k) : V) (↑(fixedTarget k) : V) := by
    rw [proof_empty]
    simpa only [fixedProof,fixedTarget,coe_quote_proof_eq,FirstOrder.Sentence.coe_quote_eq_quote] using
      (proof_of_quote_proof (V:=V) (fixed k).get)
  rw [target_exact] at hp
  have H := fourTermState_checked (⌜matrix k⌝ : F V 4) a b c d hp
  dsimp only
  simp only [arithmeticCongruenceState,Program.eval_call,Program.eval_pair,Program.eval_constant,
    Program.eval_arg,target_exact]
  exact ⟨H.1.trans (congrArg (fun F : F V 0 => F.val) (instanceFormula_exact k a b c d)),H.2⟩

end
end PropSnd.NumeralRule.NativeArithmeticCongruencePR
