import PropSnd.NumeralRule.NativeLiteralMulAddGraph
import PropSnd.NumeralRule.NativeSixBinderSpecialize
import PropSnd.NumeralRule.NativeLiteralAdjoinProof
import PropSnd.NumeralRule.NativeLiteralVectorImpArithmetic
import PropSnd.NumeralRule.PositiveHistoryTerminalArithmetic

namespace PropSnd.NumeralRule.NativeLiteralVectorImp
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Definability NativeProofNumeralSpecialize FinitePAProof
open PositiveHistory
open NativeFixedNormalize (normalFormula normalFormula_eval)
open PropSnd.Arithmetic.Code (interp_neg interp_conj)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

open private Tag Pair IGraph from PropSnd.NumeralRule.NativeLiteralVectorImpArithmetic

attribute [local irreducible] vectorImpCoefficient

private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n

def targetF (p q : V) : F V 0 :=
  (⌜IGraph⌝ : F V 3).subst ![SNum (Code.imp p q),SNum p,SNum q]

private theorem tagNumeral_quote {n : Nat} (k : Nat) :
    (⌜(tagNumeral k : ClosedSemiterm ℒₒᵣ n)⌝ : Bootstrapping.Semiterm V ℒₒᵣ n).val =
      successorNumeral (↑k : V) := by
  induction k with
  | zero =>
    simp [tagNumeral,successorNumeral_zero,FirstOrder.Semiterm.empty_typed_quote_def,
      Bootstrapping.Arithmetic.zero,qqFunc_absolute,qqFuncN_eq_qqFunc]
  | succ k ih =>
    rw [tagNumeral,FirstOrder.Semiterm.empty_typed_quote_add,Nat.cast_succ,successorNumeral_succ]
    rw [←ih]
    simp [FirstOrder.Semiterm.empty_typed_quote_def,
      Bootstrapping.Arithmetic.one,qqFunc_absolute,qqFuncN_eq_qqFunc]

private theorem tagNumeral_inst {n : Nat} (k : Nat) (x : Bootstrapping.SemitermVec V ℒₒᵣ n 0) :
    (⌜(tagNumeral k : ClosedSemiterm ℒₒᵣ n)⌝ : Bootstrapping.Semiterm V ℒₒᵣ n).subst x =
      SNum (↑k : V) := by
  apply Bootstrapping.Semiterm.ext
  change termSubst ℒₒᵣ x.val _ = successorNumeral _
  rw [tagNumeral_quote,successorNumeral_termSubst _ x.isSemitermVec]

open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport in
private theorem subst_quote_closed {n m : Nat}
    (f : Semisentence ℒₒᵣ n) (ts : Fin n → ClosedSemiterm ℒₒᵣ m)
    (x : Bootstrapping.SemitermVec V ℒₒᵣ m 0)
    (u : Bootstrapping.SemitermVec V ℒₒᵣ n 0)
    (hu : ∀ j, (⌜ts j⌝ : Bootstrapping.Semiterm V ℒₒᵣ m).subst x = u j) :
    (⌜f ⇜ ts⌝ : F V m).subst x = (⌜f⌝ : F V n).subst u := by
  rw [quoteSubst,Bootstrapping.Semiformula.substs_substs (L:=ℒₒᵣ)]
  congr 1
  funext j
  exact hu j

set_option maxHeartbeats 2500000 in
theorem coeff_exact (p q : V) :
    let c := Code.neg q
    let d := ⟪p,c⟫
    let e := Code.and p c
    let z := Code.imp p q
    ((⌜vectorImpCoefficient⌝ : F V 6).subst ![SNum z,SNum e,SNum d,SNum c,SNum q,SNum p]) =
      (NativeLiteralMulAddGraph.targetF q 4 1 ➝ NativeLiteralPairProof.targetF p c ➝
        NativeLiteralMulAddGraph.targetF d 4 2 ➝ NativeLiteralMulAddGraph.targetF e 4 1 ➝ targetF p q) := by
  let c := Code.neg q
  let d := ⟪p,c⟫
  let e := Code.and p c
  let z := Code.imp p q
  let x : Bootstrapping.SemitermVec V ℒₒᵣ 6 0 := ![SNum z,SNum e,SNum d,SNum c,SNum q,SNum p]
  have tag1 := subst_quote_closed Tag
    (![ #3,#4,tagNumeral 4,tagNumeral 1] : Fin 4 → ClosedSemiterm ℒₒᵣ 6)
    x ![SNum c,SNum q,SNum (4:V),SNum (1:V)] (by
      intro j
      fin_cases j
      · simp [x]
      · simp [x]
      · exact tagNumeral_inst 4 x
      · simpa only [Nat.cast_one] using tagNumeral_inst 1 x)
  have pair1 := subst_quote_closed Pair
    (![ #2,#5,#3] : Fin 3 → ClosedSemiterm ℒₒᵣ 6)
    x ![SNum d,SNum p,SNum c] (by intro j; fin_cases j <;> simp [x])
  have tag2 := subst_quote_closed Tag
    (![ #1,#2,tagNumeral 4,tagNumeral 2] : Fin 4 → ClosedSemiterm ℒₒᵣ 6)
    x ![SNum e,SNum d,SNum (4:V),SNum (2:V)] (by
      intro j
      fin_cases j
      · simp [x]
      · simp [x]
      · exact tagNumeral_inst 4 x
      · exact tagNumeral_inst 2 x)
  have tag3 := subst_quote_closed Tag
    (![ #0,#1,tagNumeral 4,tagNumeral 1] : Fin 4 → ClosedSemiterm ℒₒᵣ 6)
    x ![SNum z,SNum e,SNum (4:V),SNum (1:V)] (by
      intro j
      fin_cases j
      · simp [x]
      · simp [x]
      · exact tagNumeral_inst 4 x
      · simpa only [Nat.cast_one] using tagNumeral_inst 1 x)
  have done := subst_quote_closed IGraph
    (![ #0,#5,#4] : Fin 3 → ClosedSemiterm ℒₒᵣ 6)
    x ![SNum z,SNum p,SNum q] (by intro j; fin_cases j <;> simp [x])
  change (⌜vectorImpCoefficient⌝ : F V 6).subst x = _
  simp only [vectorImpCoefficient,LCWQIsoGödelQuote.imply,Bootstrapping.Semiformula.substs_imp]
  rw [tag1,pair1,tag2,tag3,done]
  rfl


end
end PropSnd.NumeralRule.NativeLiteralVectorImp
