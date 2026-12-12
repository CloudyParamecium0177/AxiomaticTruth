import PropSnd.NumeralRule.NativeLiteralPairProof
import PropSnd.NumeralRule.NativeFourBinderSpecialize
namespace PropSnd.NumeralRule.NativeSeedFour
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Definability NativeFixedNormalize
open NativeProofNumeralSpecialize (binderFold binderFold_checked binderFold_four_target Prefix SNum)
open FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
set_option maxRecDepth 3000
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : Nat) :=
  Bootstrapping.Semiformula V ℒₒᵣ n

open private arr adj st st_checked from PropSnd.NumeralRule.NativeLiteralPairProof

def seedFour (φ : Semisentence ℒₒᵣ 4) (d : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' φ)
    (values : List Program) : Program :=
  .call (binderFold 4) (.pair (st _ d) (arr values))

theorem seedFour_checked (φ : Semisentence ℒₒᵣ 4) (d : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' φ)
    (input : V) (a b c f : Program) :
    let s := (seedFour φ d [a,b,c,f]).eval input
    Proof 0 (π₁ s) (π₂ s) ∧ π₂ s = ((⌜φ⌝ : F V 4).subst
      ![SNum (f.eval input),SNum (c.eval input),
        SNum (b.eval input),SNum (a.eval input)]).val := by
  let A : F V 4 := ⌜φ⌝
  let C : F V 0 := ∀' ∀' ∀' ∀' A
  have hq : ((⌜(∀' ∀' ∀' ∀' φ : Sentence ℒₒᵣ)⌝ : Nat):V) = C.val :=
    (FirstOrder.Sentence.coe_quote_eq_quote (V:=V) (∀' ∀' ∀' ∀' φ : Sentence ℒₒᵣ)).trans (by simp [C,A,FirstOrder.Sentence.quote_eq])
  have hp : Prefix 4 C.val := .succ (.succ (.succ (.succ (.zero A.isSemiformula.isUFormula))))
  let k : Nat := ⌜d.get⌝
  let xs : V := ?[a.eval input,b.eval input,c.eval input,f.eval input]
  have hh : Proof (0:V) (↑k : V) C.val := by
    rw [proof_empty,←hq,
      FirstOrder.Sentence.coe_quote_eq_quote (V:=V) (∀' ∀' ∀' ∀' φ : Sentence ℒₒᵣ),
      show (↑k : V) = ⌜d.get⌝ from coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ) _]
    exact proof_of_quote_proof (V:=V) d.get
  have eq : (seedFour φ d [a,b,c,f]).eval input =
      (binderFold 4).eval ⟪⟪(↑k : V),C.val⟫,xs⟫ := by
    simp only [seedFour,Program.eval_call,Program.eval_pair,arr,List.foldr_cons,List.foldr_nil,
      adj,Program.eval_plus,Program.eval_one,Program.eval_zero,←adjoin_def,st,Program.eval_constant,hq]
    dsimp only [k,xs]
  dsimp only
  rw [eq]
  refine ⟨binderFold_checked (0:V) 4 (↑k : V) C.val xs hp hh, ?_⟩
  dsimp only [C,xs,A]
  have ht := binderFold_four_target (↑k : V) (a.eval input) (b.eval input) (c.eval input)
    (f.eval input) (⌜φ⌝ : F V 4)
  rw [ht]
end
end PropSnd.NumeralRule.NativeSeedFour
