import PropSnd.NumeralRule.NativeLiteralJointGraphPR
import PropSnd.NumeralRule.NativeFiveBinderSpecialize

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeProofNumeralSpecialize NativeLiteralVectorImp PositiveHistory PropSnd.Definability
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) := Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev T (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V:=V) (L:=ℒₒᵣ)

open NativeFixedNormalize (normalFormula normalFormula_eval)
open NamedEncode WitnessVectorBase

open private arr adj from PropSnd.NumeralRule.NativeLiteralPairProof

private def constPair (f : Sentence ℒₒᵣ) (h : PA ⊢ f) : Program :=
  .pair (.constant (⌜h.get⌝ : ℕ)) (.constant (⌜f⌝ : ℕ))

private theorem constPair_eq (f : Sentence ℒₒᵣ) (h : PA ⊢ f) (x : V) :
    (constPair f h).eval x = (⟪(⌜h.get⌝ : V),(⌜f⌝ : V)⟫ : V) := by
  simp only [constPair,Program.eval_pair,Program.eval_constant,
    coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ) h.get, FirstOrder.Sentence.coe_quote_eq_quote (V:=V) f]

def wireSeed3 (B : Semisentence ℒₒᵣ 3) (h : PA ⊢ ∀' ∀' ∀' B)
    (a b c : Program) : Program :=
  .call (binderFold 3) (.pair (constPair _ h) (arr [a,b,c]))

attribute [local irreducible] constPair binderFold in
theorem wireSeed3_checked (B : Semisentence ℒₒᵣ 3) (h : PA ⊢ ∀' ∀' ∀' B)
    (a b c : Program) (t : V) :
    let s := (wireSeed3 B h a b c).eval t
    Proof 0 (π₁ s) (π₂ s) ∧
      π₂ s = ((⌜B⌝ : F V 3).subst ![SNum (c.eval t),SNum (b.eval t),SNum (a.eval t)]).val := by
  intro s
  let M : F V 3 := ⌜B⌝
  let v : F V 0 := ∀' ∀' ∀' M
  let z : V := ⌜h.get⌝
  have e : (⌜(∀' ∀' ∀' B : Sentence ℒₒᵣ)⌝ : V) = v.val := by
    simp only [v,M,FirstOrder.Sentence.quote_eq,LCWQIsoGödelQuote.all]
  have hd : Proof 0 z v.val := by
    rw [proof_empty,← e]
    exact proof_of_quote_proof (V:=V) (L:=ℒₒᵣ) h.get
  have hp : Prefix 3 v.val := .succ (.succ (.succ (.zero M.isSemiformula.isUFormula)))
  have eq : s = (binderFold 3).eval ⟪⟪z,v.val⟫,?[a.eval t,b.eval t,c.eval t]⟫ := by
    simp only [s,wireSeed3,Program.eval_call,Program.eval_pair,constPair_eq,e,z,arr,adj,
      List.foldr_cons,List.foldr_nil,Program.eval_zero,Program.eval_one,Program.eval_plus,←adjoin_def]
  rw [eq]
  exact ⟨binderFold_checked (0:V) 3 _ _ _ hp hd,
    binderFold_three_target z (a.eval t) (b.eval t) (c.eval t) M⟩

def wireSeed5 (B : Semisentence ℒₒᵣ 5) (h : PA ⊢ ∀' ∀' ∀' ∀' ∀' B)
    (a b c d e : Program) : Program :=
  .call (binderFold 5) (.pair (constPair _ h) (arr [a,b,c,d,e]))

attribute [local irreducible] constPair binderFold in
theorem wireSeed5_checked (B : Semisentence ℒₒᵣ 5) (h : PA ⊢ ∀' ∀' ∀' ∀' ∀' B)
    (a b c d e : Program) (t : V) :
    let s := (wireSeed5 B h a b c d e).eval t
    Proof 0 (π₁ s) (π₂ s) ∧
      π₂ s = ((⌜B⌝ : F V 5).subst ![SNum (e.eval t),SNum (d.eval t),SNum (c.eval t),SNum (b.eval t),SNum (a.eval t)]).val := by
  intro s
  let M : F V 5 := ⌜B⌝
  let v : F V 0 := ∀' ∀' ∀' ∀' ∀' M
  let z : V := ⌜h.get⌝
  have he : (⌜(∀' ∀' ∀' ∀' ∀' B : Sentence ℒₒᵣ)⌝ : V) = v.val := by
    simp only [v,M,FirstOrder.Sentence.quote_eq,LCWQIsoGödelQuote.all]
  have hd : Proof 0 z v.val := by
    rw [proof_empty,← he]
    exact proof_of_quote_proof (V:=V) (L:=ℒₒᵣ) h.get
  have hp : Prefix 5 v.val := .succ (.succ (.succ (.succ (.succ (.zero M.isSemiformula.isUFormula)))))
  have eq : s = (binderFold 5).eval ⟪⟪z,v.val⟫,?[a.eval t,b.eval t,c.eval t,d.eval t,e.eval t]⟫ := by
    simp only [s,wireSeed5,Program.eval_call,Program.eval_pair,constPair_eq,he,z,arr,adj,
      List.foldr_cons,List.foldr_nil,Program.eval_zero,Program.eval_one,Program.eval_plus,←adjoin_def]
  rw [eq]
  exact ⟨binderFold_checked (0:V) 5 _ _ _ hp hd,
    binderFold_five_target z (a.eval t) (b.eval t) (c.eval t) (d.eval t) (e.eval t) M⟩

end
end PropSnd.NumeralRule.NativeJointTerminal

