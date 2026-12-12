import TruthLib.RigidityArithmeticUpperSatProofMergeFrontier
import TruthLib.RigidityArithmeticUpperSatProofFrontierVector
import TruthLib.RigidityArithmeticUpperSatProofMergeLift
import TruthLib.RigidityArithmeticUpperSatScheduleTail
import TruthLib.RigidityArithmeticUpperSatProofBoundShift

/-! Formula-level frontier conversion for the actual mixed schedule.
The common source's pre-existing free names are shifted explicitly
as well as free names introduced by opening scheduled binders. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 620000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

variable {pos : M → M → M}

noncomputable def frontierMatrix (x i p : M) : M := subst ℒₒᵣ x (shiftBy i p)

theorem frontierMatrix_unselected {o off old used i n x y p : M}
    (hx : FrontierVec pos o off old used i n x) (hy : FrontierVec pos o off old used (i+1) n y)
    (hp : IsSemiformula ℒₒᵣ (old+n) p)
    (hPos : ∀ j, old-used ≤ j → j<old → pos o (off+(old-(j+1))) < i) :
    shift ℒₒᵣ (frontierMatrix x i p) = frontierMatrix y (i+1) p := by
  unfold frontierMatrix
  rw [shift_substs (shiftBy_semiformula hp i) hx.typed,←shiftBy_succ,hx.unselected hy hPos]

theorem frontierMatrix_selected {o off old used i n x y p : M}
    (hx : FrontierVec pos o off old used i n x) (hy : FrontierVec pos o off old (used+1) (i+1) n y)
    (hp : IsSemiformula ℒₒᵣ (old+n) p)
    (hu : used<old) (hPos : pos o (off+used)=i)
    (hOld : ∀ j, old-used ≤ j → j<old → pos o (off+(old-(j+1)))<i) :
    subst ℒₒᵣ (frontierFreshVec (old-(used+1))) (shift ℒₒᵣ (frontierMatrix x i p)) =
      frontierMatrix y (i+1) p := by
  let r := old-(used+1)
  have hr : r+1 = old-used := by
    simpa [r] using (Arithmetic.sub_succ_add_succ hu (0:M))
  have hf : IsSemitermVec ℒₒᵣ (old-used) r (frontierFreshVec r) := by
    rw [←hr]
    exact frontierFreshVec_typed r
  unfold frontierMatrix
  rw [shift_substs (shiftBy_semiformula hp i) hx.typed,←shiftBy_succ,
    substs_substs (shiftBy_semiformula hp _) hf hx.typed.termShiftVec,hx.selected hy hu hPos hOld]

/-- Actual native opening through the remaining mixed suffix. It does
not select any variable from the unselected side. -/
theorem free_frontier_suffix_selected {o off old used i n x y p v : M}
    (hx : FrontierVec pos o off old used i n x) (hy : FrontierVec pos o off old (used+1) (i+1) n y)
    (hp : IsSemiformula ℒₒᵣ (old+n) p)
    (hu : used<old) (hv : len v = old-(used+1)) (hPos : pos o (off+used)=i)
    (hOld : ∀ j, old-used ≤ j → j<old → pos o (off+(old-(j+1)))<i) :
    free ℒₒᵣ (wrap v (frontierMatrix x i p)) =
      wrap v (frontierMatrix y (i+1) p) := by
  have hr : len v+1 = old-used := by
    rw [hv]
    simpa using (Arithmetic.sub_succ_add_succ hu (0:M))
  have hMatrix : IsSemiformula ℒₒᵣ (1+len v) (frontierMatrix x i p) := by
    rw [add_comm,hr]
    exact (shiftBy_semiformula hp i).subst hx.typed
  rw [free,wrap_old_shift v _ (1:M) hMatrix]
  change subst ℒₒᵣ ?[^&0] (wrap v (shift ℒₒᵣ (frontierMatrix x i p))) = _
  rw [subst_wrap_mixed v (by simp : IsSemitermVec ℒₒᵣ (1:M) 0 ?[^&0]) hMatrix.shift]
  rw [hv]
  exact congrArg (wrap v) (frontierMatrix_selected hx hy hp hu hPos hOld)

theorem shift_frontier_suffix_unselected {o off old used i n x y p v : M}
    (hx : FrontierVec pos o off old used i n x) (hy : FrontierVec pos o off old used (i+1) n y)
    (hp : IsSemiformula ℒₒᵣ (old+n) p) (hv : len v = old-used)
    (hPos : ∀ j, old-used ≤ j → j<old → pos o (off+(old-(j+1)))<i) :
    shift ℒₒᵣ (wrap v (frontierMatrix x i p)) =
      wrap v (frontierMatrix y (i+1) p) := by
  have hMatrix : IsSemiformula ℒₒᵣ (0+len v) (frontierMatrix x i p) := by
    rw [zero_add,hv]
    exact (shiftBy_semiformula hp i).subst hx.typed
  rw [wrap_old_shift v _ 0 hMatrix,frontierMatrix_unselected hx hy hp hPos]

end TruthLib.RigidityArithmeticUpper.SatBlock
