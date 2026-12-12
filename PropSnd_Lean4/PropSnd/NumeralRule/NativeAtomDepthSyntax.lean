import PropSnd.NumeralRule.NativeTermEqualityDepthGuard

namespace PropSnd.NumeralRule.NativeEqualityTransportCoordinates
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic NativeShiftProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def depthTermVecP : Program := .recN .arg (.call shiftVecP Program.acc)
def depthTermVec (v d : V) : V := depthTermVecP.eval ⟪d,v⟫
theorem depthTermVec_zero (v : V) : depthTermVec v 0 = v := by simp [depthTermVec,depthTermVecP]

theorem depthTermVec_step {k v d : V} (hv : IsUTermVec ℒₒᵣ k (depthTermVec v d)) :
    depthTermVec v (d+1) = termShiftVec ℒₒᵣ k (depthTermVec v d) := by
  have e := shiftVecOut_exact (depthTermVec v d) k hv
  simpa [depthTermVec,depthTermVecP,Program.eval_rec_succ,Program.acc,shiftVecOut] using e

theorem depthTermVec_legal {k n v : V} (hv : IsSemitermVec ℒₒᵣ k n v) (d : V) :
    IsSemitermVec ℒₒᵣ k n (depthTermVec v d) := by
  induction d using paInd
  · unfold depthTermVec; arith_def
  case z => simpa [depthTermVec_zero] using hv
  case step d ih => rw [depthTermVec_step ih.isUTerm]; exact ih.termShiftVec

theorem depth_rel {k r v n : V} (hr : Language.IsRel ℒₒᵣ k r) (hv : IsSemitermVec ℒₒᵣ k n v) (d : V) :
    depthFormula (^rel k r v) d = ^rel k r (depthTermVec v d) := by
  induction d using paInd
  · unfold depthFormula depthTermVec; arith_def
  case z => simp [depthFormula_zero,depthTermVec_zero]
  case step d ih =>
    have hV := (depthTermVec_legal hv d).isUTerm
    rw [depthFormula_step (by rw [ih]; simp [hr,hV]),ih,shift_rel hr hV,depthTermVec_step hV]

theorem depth_nrel {k r v n : V} (hr : Language.IsRel ℒₒᵣ k r) (hv : IsSemitermVec ℒₒᵣ k n v) (d : V) :
    depthFormula (^nrel k r v) d = ^nrel k r (depthTermVec v d) := by
  induction d using paInd
  · unfold depthFormula depthTermVec; arith_def
  case z => simp [depthFormula_zero,depthTermVec_zero]
  case step d ih =>
    have hV := (depthTermVec_legal hv d).isUTerm
    rw [depthFormula_step (by rw [ih]; simp [hr,hV]),ih,shift_nrel hr hV,depthTermVec_step hV]

theorem depth_verum (d : V) : depthFormula (^⊤ : V) d = ^⊤ := by
  induction d using paInd
  · unfold depthFormula; arith_def
  case z => simp [depthFormula_zero]
  case step d ih => rw [depthFormula_step (by rw [ih]; simp),ih,shift_verum (L:=ℒₒᵣ)]

theorem depth_falsum (d : V) : depthFormula (^⊥ : V) d = ^⊥ := by
  induction d using paInd
  · unfold depthFormula; arith_def
  case z => simp [depthFormula_zero]
  case step d ih => rw [depthFormula_step (by rw [ih]; simp),ih,shift_falsum (L:=ℒₒᵣ)]

end
end PropSnd.NumeralRule.NativeEqualityTransportCoordinates
