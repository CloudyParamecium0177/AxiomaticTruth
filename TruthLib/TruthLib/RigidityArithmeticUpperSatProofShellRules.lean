import TruthLib.RigidityArithmeticUpperSatProofAllEmpty

/-! Existence, elimination and weakening of a signed native reader shell. All three eigenvariables are explicit; the arbitrary internal child is kept in the PA proof. -/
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

theorem nativeShell_shift {C : Bootstrapping.Semiformula M ℒₒᵣ 3} (d : Bool) (hc : C.shift = C) :
    (nativeShell d C).shift = nativeShell d C := by
  simp [nativeShell,stepBody,Bootstrapping.Semiformula.shift_substs,hc,typed_quote_shift,
    Matrix.vecHead,Matrix.vecTail]

theorem nativeShellAt_shift {C : Bootstrapping.Semiformula M ℒₒᵣ 3} (d : Bool)
    (hc : C.shift = C) (v m : M) (e : Term M ℒₒᵣ) :
    (nativeShellAt d C v m e).shift = nativeShellAt d C v m e.shift := by
  simp [nativeShellAt,Bootstrapping.Semiformula.shift_substs,nativeShell_shift d hc,
    Matrix.vecHead,Matrix.vecTail]

theorem tprovable_shell_intro (d : Bool) (C : Bootstrapping.Semiformula M ℒₒᵣ 3)
    (v m : M) (e z w u : Term M ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      shellGuardAt d v m e z w u 🡒 C.subst ![w,z,𝕹 m] 🡒 nativeShellAt d C v m e := by
  have h := tprovable_exsItr_of_assignment (k:=3)
    (shellFrame ⌜polarityGuard d⌝ v m e ⋏ shellFrame (stepBody C) v m e) ![z,w,u]
  rw [Bootstrapping.Semiformula.substs_and,shellFrame_guardAt,shellFrame_childAt] at h
  have h' : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      (shellGuardAt d v m e z w u ⋏ C.subst ![w,z,𝕹 m]) 🡒 nativeShellAt d C v m e := by
    rw [nativeShellAt_frame]
    exact h
  generalize shellGuardAt d v m e z w u = G at h' ⊢
  generalize C.subst ![w,z,𝕹 m] = P at h' ⊢
  generalize nativeShellAt d C v m e = Q at h' ⊢
  cl_prover [h']

theorem tprovable_shell_elim {C : Bootstrapping.Semiformula M ℒₒᵣ 3} (d : Bool)
    (hc : C.shift = C) (v m : M) (e : Term M ℒₒᵣ) (R : Formula M ℒₒᵣ)
    (h : let z := nativeFreshNames (M:=M) 3
         (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
           shellGuardAt d v m e.shift.shift.shift (z 0) (z 1) (z 2) 🡒
             C.subst ![z 1,z 0,𝕹 m] 🡒 R.shift.shift.shift) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeShellAt d C v m e 🡒 R := by
  let z := nativeFreshNames (M:=M) 3
  have hz : nativeFreshNames (M:=M) 3 = ![z 0,z 1,z 2] := by
    apply funext
    simp [Fin.forall_fin_succ,z]
  have hs : (stepBody C).shift = stepBody C := by
    simp [stepBody,Bootstrapping.Semiformula.shift_substs,hc,Matrix.vecHead,Matrix.vecTail]
  rw [nativeShellAt_frame]
  apply tprovable_exsItr_imp_of_free (k:=3)
  change (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
    ((Bootstrapping.Semiformula.shift^[3] _).subst (nativeFreshNames 3)) 🡒 _
  rw [Bootstrapping.Semiformula.shift_iterate_and,Bootstrapping.Semiformula.substs_and,hz]
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,shellFrame_shift,typed_quote_shift,hs,
    shellFrame_guardAt,shellFrame_childAt]
  dsimp only at h
  generalize shellGuardAt d v m e.shift.shift.shift (z 0) (z 1) (z 2) = G at h ⊢
  generalize C.subst ![z 1,z 0,𝕹 m] = P at h ⊢
  generalize R.shift.shift.shift = Q at h ⊢
  cl_prover [h]

noncomputable def guardTuple (d : Bool) (v m : M) (e z w : Term M ℒₒᵣ) :
    Bootstrapping.Semiformula M ℒₒᵣ 1 :=
  (⌜polarityGuard d⌝ : Bootstrapping.Semiformula M ℒₒᵣ 6).subst
    ![z.bShift,w.bShift,Bootstrapping.Semiterm.bvar 0,𝕹 v,e.bShift,𝕹 m]

theorem guardTuple_free (d : Bool) (v m : M) (e z w : Term M ℒₒᵣ) :
    (guardTuple d v m e z w).free =
      shellGuardAt d v m e.shift z.shift w.shift (Bootstrapping.Semiterm.fvar 0) := by
  simp [guardTuple,shellGuardAt,Bootstrapping.Semiformula.free,
    Bootstrapping.Semiformula.shift_substs,typed_quote_shift,Bootstrapping.Semiformula.substs_substs,
    ←Bootstrapping.Semiterm.bShift_shift_comm,Matrix.vecHead,Matrix.vecTail]

theorem tprovable_shell_intro_tuple {C : Bootstrapping.Semiformula M ℒₒᵣ 3} (d : Bool)
    (hc : C.shift = C) (v m : M) (e z w : Term M ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      (∃¹ guardTuple d v m e z w) 🡒 C.subst ![w,z,𝕹 m] 🡒 nativeShellAt d C v m e := by
  apply TProof.exs_imp_of_free
  rw [guardTuple_free,Bootstrapping.Semiformula.shift_imp,nativeShellAt_shift d hc]
  simpa [Bootstrapping.Semiformula.shift_substs,hc,Matrix.vecHead,Matrix.vecTail] using
    tprovable_shell_intro d C v m e.shift z.shift w.shift (Bootstrapping.Semiterm.fvar 0)

end TruthLib.RigidityArithmeticUpper.SatBlock
