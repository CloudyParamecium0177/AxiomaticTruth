import PropSnd.NumeralRule.PositiveHistoryD3FreshNative
import PropSnd.NumeralRule.NativeJointFreshWitnessCorePR

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof PositiveHistory NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev FInst (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev TInst (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :=
  Bootstrapping.Term V ℒₒᵣ
open private d3FreshBody_instance from PropSnd.NumeralRule.PositiveHistoryD3FreshNative in
theorem jointFreshWitnessP_checked (i K : V) (r s : TInst V) (S dT dQ : V)
    (hS : IsFormulaSet ℒₒᵣ S)
    (hF : (d3FreshBranch i K r).val ∈ S)
    (hT : PA.DerivationOf dT (insert (openTerminalAt (SNum K) r s).val S))
    (hQ : PA.DerivationOf dQ (insert (∀' d3RangeQueryBody i K s : FInst V 0).val S)) :
    let M := d3FreshBody i K r
    let T := openTerminalAt (SNum K) r s
    let Q : FInst V 0 := ∀' d3RangeQueryBody i K s
    PA.DerivationOf (jointFreshWitnessP.eval ⟪S,M.val,s.val,T.val,Q.val,dT,dQ⟫) S := by
  intro M T Q
  apply jointFreshWitnessGenericP_checked M s T Q S dT dQ hS hF hT hQ
  change (M.subst ![s]).val = (T ⋏ Q).val
  exact congrArg (fun f : FInst V 0 => f.val) (d3FreshBody_instance i K r s)

end
end PropSnd.NumeralRule.NativeJointTerminal

