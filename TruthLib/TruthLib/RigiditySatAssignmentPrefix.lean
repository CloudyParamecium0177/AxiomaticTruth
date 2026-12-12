import TruthLib.RigiditySatAssignmentState

/-! The arithmetic normalizer chooses exactly the same two prefixes after
closing an internal ambient assignment. No semantic truth is used. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic PAAxiomPrefixes SigmaStarSeed InternalPrefix.Merge InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def SamePrefixes (p q : M) : Prop :=
  π₁ (π₁ p) = π₁ (π₁ q) ∧ π₁ (π₂ p) = π₁ (π₂ q)

theorem closeMatrixAmbient_wf {k e p : M} (hp : IsSemiformula ℒₒᵣ (k+len e) p) :
    IsSemiformula ℒₒᵣ k (closeMatrixAmbient k e p) :=
  hp.subst (retainPrefixVec_wf k e)

/-- The two prefix projections of the full assignment state equation. -/
theorem compile_closeMatrixAmbient_prefix {k e p : M}
    (hp : IsSemiformula ℒₒᵣ (k+len e) p) :
    SamePrefixes (compile (k+len e) p) (compile k (closeMatrixAmbient k e p)) := by
  rw [← compile_closeMatrixAmbient_state hp]
  simp [SamePrefixes,closeState,closeCandidate]

theorem closeMatrixAmbient_zero (e p : M) :
    closeMatrixAmbient 0 e p = closeByAssignment p e := by
  simp [closeMatrixAmbient,retainPrefixVec,closeByAssignment]

/-- The actual stage-admission test is unchanged under closing an internal
ambient assignment. This does not yet assert equality of the Sat outputs. -/
theorem sigmaPullback_close_iff {c p e : M} (hp : IsSemiformula ℒₒᵣ (len e) p) :
    SigmaPullback c (len e) p ↔ SigmaPullback c 0 (closeByAssignment p e) := by
  have h := compile_closeMatrixAmbient_prefix (k:=0) (e:=e) (p:=p) (by simpa using hp)
  have eq : π₁ (π₁ (compile (len e) p)) = π₁ (π₁ (compile 0 (closeByAssignment p e))) := by
    simpa [closeMatrixAmbient_zero] using h.1
  simp [SigmaPullback,hp,closeByAssignment_wf hp,eq]

#print axioms compile_closeMatrixAmbient_prefix
#print axioms sigmaPullback_close_iff
end TruthLib.RigidityArithmeticUpper.SatBlock
