import TruthLib.SlotFrozenReplayInd
import TruthLib.SlotFrozenDataFinal
namespace TruthLib.RigidityFullReflection.Frozen
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ATPortableBounded.SlotDictionary ATPortableBounded.SlotDictionary.Frozen
open ATPortableBounded.SlotDictionary.Frozen.Data
attribute [local irreducible] Semiformula.neg Semiformula.rewAux indBodyValGraph
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

theorem checkedIndS : ff Empty.elim (chInd ⊤).sigma.val = w3475 := by verify_ind
#print axioms checkedIndS

theorem checkedIndP : ff Empty.elim (chInd ⊤).pi.val = w3510 := by verify_ind
#print axioms checkedIndP

theorem checkedStartS :
    ff Empty.elim compactPA.ch.sigma.val = .disj (compactList minus) w3475 := by
  change F.disj (ff Empty.elim (compactQuoteList nativePAMinusList).val)
    (ff Empty.elim (chInd ⊤).sigma.val) = _
  rw [checkedCompactList,checkedMinus,checkedIndS]

#print axioms checkedStartS

theorem checkedStartP :
    ff Empty.elim compactPA.ch.pi.val = .disj (compactList minus) w3510 := by
  change F.disj (ff Empty.elim (compactQuoteList nativePAMinusList).val)
    (ff Empty.elim (chInd ⊤).pi.val) = _
  rw [checkedCompactList,checkedMinus,checkedIndP]

#print axioms checkedStartP
end TruthLib.RigidityFullReflection.Frozen
