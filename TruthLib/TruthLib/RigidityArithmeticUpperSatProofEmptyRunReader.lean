import TruthLib.RigidityArithmeticUpperSatProofEmptyRunGuard

/-! Native proof equivalence through any empty initial transition at either polarity. All cutoffs and words are internal, as is the payload matrix. -/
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

theorem tprovable_emptyRun_shell {v : M} (d : Bool) (C : Bootstrapping.Semiformula M ℒₒᵣ 3)
    (m : M) (e : Term M ℒₒᵣ) (hr : run (polarityBit d) v = 0) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeShellAt d C v m e 🡘 C.subst ![𝕹 v,e,𝕹 m] := by
  have h := tprovable_guarded_exs_block (k:=3) (shellFrame ⌜polarityGuard d⌝ v m e)
    (shellFrame (stepBody C) v m e) ![e,𝕹 v,𝕹 0] (tprovable_emptyRun_guard_free d m e hr)
    (by rw [shellFrame_guardAt]; exact tprovable_emptyRun_guard_ground d m e hr)
  rw [nativeShellAt_frame,←shellFrame_childAt C v m e e (𝕹 v) (𝕹 0)]
  exact h

theorem tprovable_sigmaAt_drop {v : M} (a m : M) (e : Term M ℒₒᵣ) (hr : run 0 v = 0) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeSigmaAt (a+1) v m e 🡘 nativePiAt a v m e := by
  change (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
    (sigmaNative (a+1)).subst ![𝕹 v,e,𝕹 m] 🡘 nativePiAt a v m e
  rw [sigmaNative_step]
  exact tprovable_emptyRun_shell true (piNative a) m e hr

theorem tprovable_piAt_drop {v : M} (a m : M) (e : Term M ℒₒᵣ) (hr : run 1 v = 0) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativePiAt (a+1) v m e 🡘 nativeSigmaAt a v m e := by
  have h := tprovable_emptyRun_shell (v:=v) false (∼sigmaNative a) m e hr
  rw [nativeShellAt,←piNative_negative_step,Bootstrapping.Semiformula.substs_neg,
    Bootstrapping.Semiformula.substs_neg] at h
  change (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ ∼nativePiAt (a+1) v m e 🡘 ∼nativeSigmaAt a v m e at h
  generalize nativePiAt (a+1) v m e = P at h ⊢
  generalize nativeSigmaAt a v m e = S at h ⊢
  cl_prover [h]

end TruthLib.RigidityArithmeticUpper.SatBlock
