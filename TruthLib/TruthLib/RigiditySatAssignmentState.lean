import TruthLib.RigiditySatClosedTermState
import TruthLib.RigiditySatAssignmentStateOps

namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic PAAxiomPrefixes InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Numeral assignment is literal closed-term substitution. Only its slot
count needs rewriting; both candidate matrices are definitionally the same. -/
theorem compile_closeMatrixAmbient_state {k e p : M}
    (hp : IsSemiformula ℒₒᵣ (k+len e) p) :
    closeState k e (compile (k+len e) p) = compile k (closeMatrixAmbient k e p) := by
  have hc : ClosedTerms (numeralVector e) := by
    unfold ClosedTerms
    rw [numeralVector_len]
    exact numeralVector_semiterVec e
  have hp' : IsSemiformula ℒₒᵣ (k+len (numeralVector e)) p := by
    rwa [numeralVector_len]
  have h := compile_closeMatrixTerms_state hc hp'
  rw [numeralVector_len] at h
  exact h

#print axioms compile_closeMatrixAmbient_state
end TruthLib.RigidityArithmeticUpper.SatBlock
