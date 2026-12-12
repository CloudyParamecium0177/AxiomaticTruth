import TruthLib.RigidityArithmeticUpperSatProofBlockAllBoolean

/-! Object-proof inference at one exact scheduled binder. The old
unselected side is shifted, not opened. The opened Boolean hypothesis
can have arbitrary native matrix or suffix codes and ambient names. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 520000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def mergeTypedBool {n : ℕ} (meet : Bool)
    (P Q : Bootstrapping.Semiformula M ℒₒᵣ n) : Bootstrapping.Semiformula M ℒₒᵣ n :=
  if meet then P ⋏ Q else P ⋎ Q

noncomputable def mergeTypedQuant (b : M) (P : Bootstrapping.Semiformula M ℒₒᵣ 1) :
    Formula M ℒₒᵣ := if b=0 then ∃¹ P else ∀¹ P

noncomputable def mergeVacuousLift (C : Formula M ℒₒᵣ) :
    Bootstrapping.Semiformula M ℒₒᵣ 1 :=
  ⟨C.val,C.isSemiformula.weaken (by simp)⟩

theorem mergeVacuousLift_free (C : Formula M ℒₒᵣ) :
    (mergeVacuousLift C).free = C.shift := by
  apply Bootstrapping.Semiformula.ext
  change substs1 ℒₒᵣ (^&0) (shift ℒₒᵣ C.val) = shift ℒₒᵣ C.val
  exact subst_eq_self_of_le C.isSemiformula.shift
    (by simp : IsUTermVec ℒₒᵣ (1:M) ?[^&0])
    (by simp) (by simp)

theorem mergeTypedBool_free (d : Bool) (P Q : Bootstrapping.Semiformula M ℒₒᵣ 1) :
    (mergeTypedBool d P Q).free = mergeTypedBool d P.free Q.free := by
  cases d <;> simp [mergeTypedBool,Bootstrapping.Semiformula.free]

theorem tprovable_mergeTyped_quant_congr {P Q : Bootstrapping.Semiformula M ℒₒᵣ 1} (b : M)
    (h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ P.free 🡘 Q.free) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ mergeTypedQuant b P 🡘 mergeTypedQuant b Q := by
  have hh : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ ∀¹ (P 🡘 Q) :=
    TProof.all! (by simpa [Bootstrapping.Semiformula.free] using h)
  by_cases hb : b=0
  · simpa [mergeTypedQuant,hb] using tprovable_all_iff_exs (T := (𝗣𝗔 : ArithmeticTheory)) P Q ⨀ hh
  · simpa [mergeTypedQuant,hb] using tprovable_all_iff_all (T := (𝗣𝗔 : ArithmeticTheory)) P Q ⨀ hh

private theorem qqExss_one_native (p : M) : qqExss p 1 = ^∃ p := by
  rw [show (1:M)=0+1 by simp,qqExss_succ,qqExss_zero]

private theorem qqAlls_one_native (p : M) : qqAlls p 1 = ^∀ p := by
  rw [show (1:M)=0+1 by simp,qqAlls_succ,qqAlls_zero]

theorem tprovable_mergeTyped_scope_right (d : Bool) (b : M) (C : Formula M ℒₒᵣ)
    (P : Bootstrapping.Semiformula M ℒₒᵣ 1) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      mergeTypedBool d C (mergeTypedQuant b P) 🡘
      mergeTypedQuant b (mergeTypedBool d (mergeVacuousLift C) P) := by
  have hP : IsSemiformula ℒₒᵣ (1:M) P.val := by simp
  apply tprovable_iff_provable.mpr
  by_cases hB : b=0 <;> cases d
  · simpa [mergeTypedBool,mergeTypedQuant,mergeVacuousLift,hB,qqExss_one_native] using
      provable_disj_qqExss C.isSemiformula hP
  · simpa [mergeTypedBool,mergeTypedQuant,mergeVacuousLift,hB,qqExss_one_native] using
      provable_conj_qqExss C.isSemiformula hP
  · simpa [mergeTypedBool,mergeTypedQuant,mergeVacuousLift,hB,qqAlls_one_native] using
      provable_disj_qqAlls C.isSemiformula hP
  · simpa [mergeTypedBool,mergeTypedQuant,mergeVacuousLift,hB,qqAlls_one_native] using
      provable_conj_qqAlls C.isSemiformula hP

/-- Close a right-selected step in the native PA proof predicate. -/
theorem tprovable_merge_frontier_close_right (d : Bool) (b : M) (C : Formula M ℒₒᵣ)
    (P Q : Bootstrapping.Semiformula M ℒₒᵣ 1)
    (h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      mergeTypedBool d C.shift P.free 🡘 Q.free) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      mergeTypedBool d C (mergeTypedQuant b P) 🡘 mergeTypedQuant b Q := by
  have h' : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      (mergeTypedBool d (mergeVacuousLift C) P).free 🡘 Q.free := by
    rwa [mergeTypedBool_free,mergeVacuousLift_free]
  have hh := tprovable_mergeTyped_quant_congr b h'
  have hs := tprovable_mergeTyped_scope_right d b C P
  generalize mergeTypedBool d C (mergeTypedQuant b P) = X at hs ⊢
  generalize mergeTypedQuant b (mergeTypedBool d (mergeVacuousLift C) P) = Y at hs hh
  generalize mergeTypedQuant b Q = Z at hh ⊢
  cl_prover [hs,hh]

/-- Mirror inference. This keeps the original matrix order on both
sides, using an actual PA propositional conversion. -/
theorem tprovable_merge_frontier_close_left (d : Bool) (b : M) (C : Formula M ℒₒᵣ)
    (P Q : Bootstrapping.Semiformula M ℒₒᵣ 1)
    (h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      mergeTypedBool d P.free C.shift 🡘 Q.free) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      mergeTypedBool d (mergeTypedQuant b P) C 🡘 mergeTypedQuant b Q := by
  have h' : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      mergeTypedBool d C.shift P.free 🡘 Q.free := by
    generalize P.free = X at h ⊢
    generalize C.shift = Y at h ⊢
    generalize Q.free = Z at h ⊢
    cases d <;> simp [mergeTypedBool] at h ⊢ <;> cl_prover [h]
  have hh := tprovable_merge_frontier_close_right d b C P Q h'
  generalize mergeTypedQuant b P = X at hh ⊢
  generalize mergeTypedQuant b Q = Y at hh ⊢
  cases d <;> simp [mergeTypedBool] at hh ⊢ <;> cl_prover [hh]

end TruthLib.RigidityArithmeticUpper.SatBlock
