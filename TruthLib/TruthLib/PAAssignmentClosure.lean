import AlphaCentauri.Bootstrapping.PartialTruth.Assignment

/-! Free-variable assignment closes every internal formula, not only
the formulas read by a standard-complexity partial satisfaction predicate. -/
namespace TruthLib.PAAssignmentClosure
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Bootstrapping.Arithmetic (numeral_shift)
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem termFvAssign_shift_fixed (f : M) {t : M} (ht : IsUTerm ℒₒᵣ t) :
    termShift ℒₒᵣ (termFvAssign f t) = termFvAssign f t := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · simp
  · simp [numeral_shift]
  · intro k g v hg hv ih
    have ha : IsUTermVec ℒₒᵣ k (termFvAssignVec k f v) :=
      (hv.isSemitermVec.termFvAssignVec (f := f)).isUTerm
    rw [termFvAssign_func hg hv, termShift_func hg ha]
    congr 1
    apply nth_ext' k (by simp [ha]) (by simp [hv])
    intro i hi
    rw [nth_termShiftVec ha hi, nth_termFvAssignVec hv hi]
    exact ih i hi

private theorem termFvAssignVec_shift_fixed (f : M) {k v : M} (hv : IsUTermVec ℒₒᵣ k v) :
    termShiftVec ℒₒᵣ k (termFvAssignVec k f v) = termFvAssignVec k f v := by
  have ha : IsUTermVec ℒₒᵣ k (termFvAssignVec k f v) :=
    (hv.isSemitermVec.termFvAssignVec (f := f)).isUTerm
  apply nth_ext' k (by simp [ha]) (by simp [hv])
  intro i hi
  rw [nth_termShiftVec ha hi, nth_termFvAssignVec hv hi]
  exact termFvAssign_shift_fixed f (hv.nth hi)

/-- Literal fixed point of the free-variable shift after value assignment. -/
theorem fvAssign_shift_fixed (f : M) {p : M} (hp : IsUFormula ℒₒᵣ p) :
    shift ℒₒᵣ (fvAssign f p) = fvAssign f p := by
  apply IsUFormula.induction1 𝚺 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p hp
  · definability
  · intro k R v hR hv
    have ha : IsUTermVec ℒₒᵣ k (termFvAssignVec k f v) :=
      (hv.isSemitermVec.termFvAssignVec (f := f)).isUTerm
    rw [fvAssign_rel hR hv, shift_rel hR ha, termFvAssignVec_shift_fixed f hv]
  · intro k R v hR hv
    have ha : IsUTermVec ℒₒᵣ k (termFvAssignVec k f v) :=
      (hv.isSemitermVec.termFvAssignVec (f := f)).isUTerm
    rw [fvAssign_nrel hR hv, shift_nrel hR ha, termFvAssignVec_shift_fixed f hv]
  · simp
  · simp
  · intro p q hp hq ihp ihq
    rw [fvAssign_and hp hq, shift_and hp.fvAssign hq.fvAssign, ihp, ihq]
  · intro p q hp hq ihp ihq
    rw [fvAssign_or hp hq, shift_or hp.fvAssign hq.fvAssign, ihp, ihq]
  · intro p hp ih
    rw [fvAssign_all hp, shift_all hp.fvAssign, ih]
  · intro p hp ih
    rw [fvAssign_exs hp, shift_exs hp.fvAssign, ih]

/-- Assignment closes all free names, retaining the original bound arity. -/
theorem fvAssign_closes (f : M) {n p : M} (hp : IsSemiformula ℒₒᵣ n p) :
    (ℒₒᵣ).IsSemisentence n (fvAssign f p) :=
  .of_shift_eq hp.fvAssign (fvAssign_shift_fixed f hp.isUFormula)

end TruthLib.PAAssignmentClosure
