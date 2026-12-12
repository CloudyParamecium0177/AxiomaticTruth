import TruthLib.RigidityArithmeticUpperSatA

/-! Exact front-end code on an already homogeneous existential block.
The unboundedness guard excludes a prefix layer that the actual
normalizer intentionally retains as part of a bounded matrix. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 600000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private instance compile_definable : 𝚺ᴬ₁-Function₂ (compile : M → M → M) :=
  (show 𝚺ᴬ₁-Function₂ (compile : M → M → M) via compileGraph from .mk fun w => by
    have he : (![w 0,w 1,w 2] : Fin 3 → M) = w := by
      apply funext
      simp [Fin.forall_fin_succ]
    rw [←he]
    exact compileGraph_iff (w 0) (w 1) (w 2)).to_definable

theorem compile_first_homogeneous_exists {k p : M}
    (hp : IsSemiformula ℒₒᵣ k p) (hb : IsBounded p)
    (hU : ∀ j≤k, j≠0 → ¬ IsBounded (qqExss p j)) :
    π₁ (compile 0 (qqExss p k)) = ⟪repeatVec 0 k,p⟫ := by
  suffices ∀ j≤k, π₁ (compile (k-j) (qqExss p j)) = ⟪repeatVec 0 j,p⟫ by
    simpa using this k le_rfl
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    intro _
    simp [compile_bounded hp hb,leaf]
  case succ j ih =>
    intro hj
    have hjk : j≤k := le_trans (by simp : j ≤ j+1) hj
    have hlt : j < k := lt_iff_succ_le.mpr hj
    have hs : k-(j+1)+1 = k-j := by
      simpa using sub_succ_add_succ hlt (0:M)
    have ht : IsSemiformula ℒₒᵣ (k-j) (qqExss p j) :=
      IsSemiformula.qqExss (by simpa [tsub_add_cancel_of_le hjk] using hp)
    rw [qqExss_succ,compile_exs ht.isUFormula,hs]
    have hn := hU (j+1) hj (by simp)
    rw [qqExss_succ] at hn
    simp [favorBounded,hn,bindSig,prepend,ih hjk]

theorem run_repeat_zero (k : M) : run 0 (repeatVec 0 k) = k := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih => simp [repeatVec_succ,ih]

theorem sigmaRank_repeat_zero_le_one (k : M) : sigmaRank (repeatVec 0 k) ≤ 1 := by
  rcases zero_or_succ k with rfl | ⟨j,rfl⟩
  · simp [sigmaRank]
  · rw [sigmaRank,ite_eq_left (by right; rw [repeatVec_succ]; simp),blocks_repeat_succ]

theorem frontGraph_homogeneous_exists {k p : M}
    (hp : IsSemiformula ℒₒᵣ k p) (hb : IsBounded p)
    (hU : ∀ j≤k, j≠0 → ¬ IsBounded (qqExss p j)) :
    (M ⊧/![(1:M),repeatVec 0 k,p,qqExss p k,0] frontGraph.val) := by
  have h := compile_first_homogeneous_exists hp hb hU
  have hs : IsSemiformula ℒₒᵣ 0 (qqExss p k) := IsSemiformula.qqExss (by simpa using hp)
  simp [frontGraph_iff,SigmaPullback,h,hs,sigmaRank_repeat_zero_le_one]

end TruthLib.RigidityArithmeticUpper.SatBlock
