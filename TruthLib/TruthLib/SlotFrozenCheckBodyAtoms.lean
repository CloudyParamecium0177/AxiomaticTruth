import TruthLib.SlotFrozenReplayRoots
import TruthLib.SlotFrozenDataBody
import TruthLib.SlotFrozenCheckBase
namespace TruthLib.RigidityFullReflection.Frozen
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ATPortableBounded.SlotDictionary ATPortableBounded.SlotDictionary.Frozen
open TruthLib.RigidityCompactLiteral TruthLib.RigidityFullReflection.SlotDictionary
open RigidityCompactStages
open ATPortableBounded.SlotDictionary.Frozen.Data
attribute [local irreducible] Semiformula.neg Semiformula.rewAux
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000


theorem checkedSubF : ff Empty.elim (substsGraph ℒₒᵣ).val = w1509 := by verify_frozen
#print axioms checkedSubF
theorem checkedImpF : ff Empty.elim (impGraph ℒₒᵣ).val = w2692 := by verify_frozen
#print axioms checkedImpF
theorem checkedAllF : ff Empty.elim qqAllDef.val = w833 := by verify_frozen
#print axioms checkedAllF

theorem checkedZeroCode : substCode (‘0’ : ArithmeticSemiterm ℕ 0) = 57 := by rfl
theorem checkedSuccCode : substCode (‘#0 + 1’ : ArithmeticSemiterm ℕ 1) =
    38877198225855817865531158779319873000933546555440524186149225496010955864986189757 := by rfl
#print axioms checkedZeroCode
#print axioms checkedSuccCode

end TruthLib.RigidityFullReflection.Frozen
