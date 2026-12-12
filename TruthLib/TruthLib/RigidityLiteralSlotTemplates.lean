import TruthLib.RigidityLiteralSlotContext
import TruthLib.RigidityCompactSSNumsContext
import TruthLib.RigidityReflectionRawAxioms

namespace TruthLib.RigidityFullReflection.RigidityCompactStages
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TruthLib.RigidityCompactLiteral
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def slotLiteral : Nat → SlotPlan
  | 0 => .numeralCode (formulaTree nthDef.val).slotPlan
  | 1 => .numeralCode (formulaTree numeralGraph.val).slotPlan
  | 2 => .numeralCode (formulaTree lenDef.val).slotPlan
  | 3 => .fourth
  | _ => .numeralCode (.lit 0)

private theorem slotLiteral_value (m x : Nat) :
    (slotLiteral x).value = (⌜(↑(literalNumber x) : ClosedSemiterm ℒₒᵣ m)⌝ : V) := by
  match x with
  | 0 => exact SlotPlan.numeral_quote nthDef.val
  | 1 => exact SlotPlan.numeral_quote numeralGraph.val
  | 2 => exact SlotPlan.numeral_quote lenDef.val
  | 3 =>
    have h := SlotPlan.numeral_quote (V := V) (m := m) (substsGraph ℒₒᵣ).val
    simpa [slotLiteral,SlotPlan.value,CodeTree.slotPlan_value,formulaTree_value,Sentence.quote_eq_encode,literalNumber] using h
  | x + 4 => simp [slotLiteral,literalNumber,SlotPlan.value]

noncomputable def slotSigmaPlan : SlotPlan := slotFormulaContext slotLiteral sigmaContext
noncomputable def slotPiPlan : SlotPlan := slotFormulaContext slotLiteral piContext

theorem slotSigmaPlan_value : (slotSigmaPlan.value : V) = (⌜sigmaTemplate⌝ : V) := by
  have h := slotFormulaContext_quote sigmaContext slotLiteral literalNumber (slotLiteral_value (V := V))
  change (slotSigmaPlan.value : V) = ⌜closeRew 2 ▹ sigmaContext⌝ at h
  rw [sigmaContext_close] at h
  exact h

theorem slotPiPlan_value : (slotPiPlan.value : V) = (⌜piTemplate⌝ : V) := by
  have h := slotFormulaContext_quote piContext slotLiteral literalNumber (slotLiteral_value (V := V))
  change (slotPiPlan.value : V) = ⌜closeRew 2 ▹ piContext⌝ at h
  rw [piContext_close] at h
  exact h
end


#print axioms slotSigmaPlan_value
#print axioms slotPiPlan_value
end TruthLib.RigidityFullReflection.RigidityCompactStages
