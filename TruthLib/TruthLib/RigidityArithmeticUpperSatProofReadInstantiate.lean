import TruthLib.RigidityArithmeticUpperSatProofReadInvariant

/-! Elimination of the single environment eigenvariable by object universal generalization and specialization. The empty tuple is discharged inside PA. -/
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

noncomputable def readBody (n v m : M) (A : Formula M ℒₒᵣ)
    (R : Bootstrapping.Semiformula M ℒₒᵣ 3) : Bootstrapping.Semiformula M ℒₒᵣ 1 :=
  nativeDecWitness (assignment n) 🡒
    (mergeVacuousLift A 🡘 R.subst ![𝕹 v,Bootstrapping.Semiterm.bvar 0,𝕹 m])

theorem readBody_free {R : Bootstrapping.Semiformula M ℒₒᵣ 3} (hR : R.shift = R)
    (n v m : M) (A : Formula M ℒₒᵣ) :
    (readBody n v m A R).free = (nativeDecode (freshZero M) (assignment n).shift 🡒
      (A.shift 🡘 R.subst ![𝕹 v,freshZero M,𝕹 m])) := by
  rw [readBody,Bootstrapping.Semiformula.free_imp,nativeDecWitness_free,
    Bootstrapping.Semiformula.free_iff,mergeVacuousLift_free]
  simp [Bootstrapping.Semiformula.free,Bootstrapping.Semiformula.shift_substs,
    Bootstrapping.Semiformula.substs_substs,hR,Matrix.vecHead,Matrix.vecTail,freshZero]

theorem mergeVacuousLift_subst (A : Formula M ℒₒᵣ) (e : Term M ℒₒᵣ) :
    (mergeVacuousLift A).subst ![e] = A := by
  apply Bootstrapping.Semiformula.ext
  change substs1 ℒₒᵣ e.val A.val = A.val
  exact subst_eq_self_of_le A.isSemiformula
    (by simp : IsUTermVec ℒₒᵣ (1:M) ?[e.val]) (by simp) (by simp)

theorem readBody_subst (n v m : M) (A : Formula M ℒₒᵣ)
    (R : Bootstrapping.Semiformula M ℒₒᵣ 3) (e : Term M ℒₒᵣ) :
    (readBody n v m A R).subst ![e] = (nativeDecode e (assignment n) 🡒
      (A 🡘 R.subst ![𝕹 v,e,𝕹 m])) := by
  simp [readBody,mergeVacuousLift_subst,nativeDecWitness,nativeDecode,
    Bootstrapping.Semiformula.substs_substs,Matrix.vecHead,Matrix.vecTail]

theorem TypedRead.specialize {n v m : M} {A : Formula M ℒₒᵣ}
    {R : Bootstrapping.Semiformula M ℒₒᵣ 3}
    (h : TypedRead n v m A R) (hR : R.shift = R) (e : Term M ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeDecode e (assignment n) 🡒
      (A 🡘 R.subst ![𝕹 v,e,𝕹 m]) := by
  have hAll : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ ∀¹ readBody n v m A R :=
    TProof.all! (by rw [readBody_free hR]; exact h)
  simpa only [readBody_subst] using TProof.specialize! hAll e

theorem tprovable_decZero :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeDecode (𝕹 0) (assignment 0) := by
  have h := tprovable_subst_numeral_of_sigma1 (T:=(𝗣𝗔 : ArithmeticTheory)) decGraph
    (w:=![(0:M),0]) (by simp)
  rw [numeral_vec_two] at h
  simpa only [assignment_zero,nativeDecode] using h

theorem openedNative_zero {p : M} (hp : IsSemiformula ℒₒᵣ 0 p) :
    openedNative hp = (⟨p,hp⟩ : Formula M ℒₒᵣ) := by
  apply Bootstrapping.Semiformula.ext
  change subst ℒₒᵣ (fvarVec 0) p = p
  rw [fvarVec_zero]
  exact subst_eq_self hp (IsSemitermVec.nil 0) (by simp)

end TruthLib.RigidityArithmeticUpper.SatBlock
