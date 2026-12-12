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

theorem checkedProv : freezeR provM = ATPortableBounded.SlotDictionary.Frozen.Data.prov := by verify_frozen_root
#print axioms checkedProv

theorem checkedSub : freezeR substsGraphRecipe = ATPortableBounded.SlotDictionary.Frozen.Data.sub := by verify_frozen_root
#print axioms checkedSub

end TruthLib.RigidityFullReflection.Frozen
