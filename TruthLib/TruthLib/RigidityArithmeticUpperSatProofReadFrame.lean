import TruthLib.RigidityArithmeticUpperSatProofFrontFrame

/-! Conditional elimination of the literal Sat front graph. All proof transformations are internal, including the comparison of the arbitrary-size payload under equal terms. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 550000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The deterministic front may be conditional. Its own witness at
the intended pair suffices; no assertion about the environment length
is postulated here. -/
theorem tprovable_guarded_exs_block_imp {k : ℕ} (G P : Bootstrapping.Semiformula M ℒₒᵣ (0+k))
    (v : Bootstrapping.SemitermVec M ℒₒᵣ (0+k) 0)
    (hFree : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      (Bootstrapping.Semiformula.shift^[k] (G.subst v)) 🡒
      ((Bootstrapping.Semiformula.shift^[k] G).subst (nativeFreshNames (0+k))) 🡒
        pointEqualities (0+k) (nativeFreshNames (0+k)) (Bootstrapping.Semiterm.shift^[k] ⨟ v)) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ G.subst v 🡒 ((∃¹^[k] (G ⋏ P)) 🡘 P.subst v) := by
  have h₁ := tprovable_point_equalities (Bootstrapping.Semiformula.shift^[k] P)
    (nativeFreshNames (0+k)) (Bootstrapping.Semiterm.shift^[k] ⨟ v)
  have fwd : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (∃¹^[k] (G ⋏ P)) 🡒 G.subst v 🡒 P.subst v := by
    apply tprovable_exsItr_imp_of_free
    change (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      ((Bootstrapping.Semiformula.shift^[k] (G ⋏ P)).subst (nativeFreshNames (0+k))) 🡒 _
    rw [Bootstrapping.Semiformula.shift_iterate_and,Bootstrapping.Semiformula.substs_and,
      Bootstrapping.Semiformula.shift_iterate_imp]
    simp only [Bootstrapping.Semiformula.shift_iterate_subst] at hFree ⊢
    generalize ((Bootstrapping.Semiformula.shift^[k] G).subst (nativeFreshNames (0+k))) = A at hFree ⊢
    generalize ((Bootstrapping.Semiformula.shift^[k] P).subst (nativeFreshNames (0+k))) = B at h₁ ⊢
    generalize ((Bootstrapping.Semiformula.shift^[k] P).subst (Bootstrapping.Semiterm.shift^[k] ⨟ v)) = C at h₁ ⊢
    generalize pointEqualities (0+k) (nativeFreshNames (0+k)) (Bootstrapping.Semiterm.shift^[k] ⨟ v) = E at hFree h₁
    generalize ((Bootstrapping.Semiformula.shift^[k] G).subst (Bootstrapping.Semiterm.shift^[k] ⨟ v)) = D at hFree ⊢
    cl_prover [hFree,h₁]
  have rev := tprovable_exsItr_of_assignment (G ⋏ P) v
  rw [Bootstrapping.Semiformula.substs_and] at rev
  generalize (∃¹^[k] (G ⋏ P)) = X at fwd rev ⊢
  generalize P.subst v = Y at fwd rev ⊢
  generalize G.subst v = Z at fwd rev ⊢
  cl_prover [fwd,rev]

theorem tprovable_nativeSatAt_reader_imp (a p v m : M) (e : Term M ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeFrontAt a p (𝕹 v) (𝕹 m) e 🡒
      (nativeSatAt a p e 🡘 nativeSigmaAt a v m e) := by
  rw [nativeSatAt_frame,←payloadFrame_at a p v m e,←frontFrame_at]
  apply tprovable_guarded_exs_block_imp (k:=2)
  let z := nativeFreshNames (M:=M) 2
  have hz : nativeFreshNames (M:=M) 2 = ![z 0,z 1] := by
    apply funext
    simp [Fin.forall_fin_succ,z]
  have h := tprovable_nativeFront_unique a p e.shift.shift (𝕹 v) (𝕹 m) (z 1) (z 0)
  rw [hz,Bootstrapping.Semiformula.shift_iterate_subst,Function.iterate_succ_apply',
    Function.iterate_succ_apply',Function.iterate_zero_apply,frontFrame_shift,frontFrame_shift,frontFrame_at]
  simpa [pointEqualities,Function.iterate_succ_apply',Matrix.vecHead,Matrix.vecTail,frontFrame_at] using h

end TruthLib.RigidityArithmeticUpper.SatBlock
