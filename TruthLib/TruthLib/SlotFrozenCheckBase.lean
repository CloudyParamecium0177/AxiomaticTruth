import TruthLib.SlotFrozenReplayRoots
import TruthLib.SlotFrozenDataRecipes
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

theorem checkedMinus : nativePAMinusList.map (ff Empty.elim) = ATPortableBounded.SlotDictionary.Frozen.Data.minus := by verify_frozen_root
#print axioms checkedMinus

theorem checkedPair : ff Empty.elim pairDef.val = w137 := by verify_frozen
#print axioms checkedPair

theorem checkedNth : ff Empty.elim nthDef.val = w444 := by verify_frozen
#print axioms checkedNth

theorem checkedNumeral : ff Empty.elim numeralGraph.val = w500 := by verify_frozen
#print axioms checkedNumeral

theorem checkedLen : ff Empty.elim lenDef.val = w568 := by verify_frozen
#print axioms checkedLen

end TruthLib.RigidityFullReflection.Frozen
