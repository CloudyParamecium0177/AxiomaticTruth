import TruthLib.EATypedEndpointGraph
import TruthLib.EATypedTermValues
import TruthLib.EATermValueGraph

/-! Fixed arithmetic term evaluation for the concrete token registry. -/
namespace TruthLib.EATypedTermValues

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EATypedPrefix

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

def leafGraph : ArithmeticSemisentence 4 :=
  “z s e i. ∃ j, !nameGraph j s i ∧ !znthDef z e j”

theorem leafGraph_spec (v : Fin 4 → V) :
    (V ⊧/v leafGraph) ↔ v 0 = (ops (V := V)).leaf (v 1) (v 2) (v 3) := by
  simp [leafGraph, nameGraph_spec, EA.znth_defined.iff, ops]

def typedStepGraph : ArithmeticSemisentence 6 :=
  EATermValues.termStepGraph tagGraph leftGraph rightGraph leafGraph

theorem typedStepGraph_spec (v : Fin 6 → V) :
    (V ⊧/v typedStepGraph) ↔
      v 0 = EATermValues.evalStep ops (v 1) (v 2) (v 3) (v 4) (znth (v 5)) :=
  EATermValues.termStepGraph_spec ops tagGraph leftGraph rightGraph leafGraph
    tagGraph_spec leftGraph_spec rightGraph_spec leafGraph_spec v

def typedValueGraph : ArithmeticSemisentence 4 :=
  “z s e i. !(EATermValues.termValueGraph typedStepGraph) z s e e i”

theorem typedValueGraph_spec (v : Fin 4 → V) :
    (V ⊧/v typedValueGraph) ↔ v 0 = value (v 1) (v 2) (v 3) := by
  simp [typedValueGraph, EATermValues.termValueGraph_spec ops _ typedStepGraph_spec, value]

end TruthLib.EATypedTermValues
