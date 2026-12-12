import TruthLib.RigidityArithmeticUpperSatProofReadBase

/-! Matched and mismatched steps of both internal reader polarities. A matched step preserves the cutoff; a mismatched step consumes one empty slot at the same word. -/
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

theorem nativeRead_sigma_bind {n p v m a : M} (hp : (ℒₒᵣ).IsSemisentence (n+1) p)
    (h : NativeRead (n+1) p v m (sigmaReaderCode (a+1))) :
    NativeRead n (^∃ p) (0 ∷ v) m (sigmaReaderCode (a+1)) := by
  have hB := (nativeRead_iff hp.isSemiformula (sigmaNative (a+1))).mp h
  rw [←openUnderBinder_free hp,sigmaNative_step] at hB
  have hB' := hB.shellBind (piNative_shift a)
  rw [←sigmaNative_step] at hB'
  have hP := IsSemiformula.exs.mpr hp.isSemiformula
  apply (nativeRead_iff hP (sigmaNative (a+1))).mpr
  have hQ : openedNative hP = ∃¹ openUnderBinder hp := by
    apply Bootstrapping.Semiformula.ext
    exact substs_ex hp.isSemiformula.isUFormula
  rw [hQ]
  exact hB'

theorem nativeRead_pi_bind {n p v m a : M} (hp : (ℒₒᵣ).IsSemisentence (n+1) p)
    (h : NativeRead (n+1) p v m (piReaderCode (a+1))) :
    NativeRead n (^∀ p) (1 ∷ v) m (piReaderCode (a+1)) := by
  have hB := ((nativeRead_iff hp.isSemiformula (piNative (a+1))).mp h).negated
  rw [←openUnderBinder_free hp,←Bootstrapping.Semiformula.free_neg,piNative_negative_step] at hB
  have hs : (∼sigmaNative a).shift = ∼sigmaNative a := by rw [Bootstrapping.Semiformula.shift_neg,sigmaNative_shift]
  have hB' := hB.shellBind hs
  rw [←piNative_negative_step,←Bootstrapping.Semiformula.neg_all] at hB'
  have hf := hB'.negated
  simp at hf
  have hP := IsSemiformula.all.mpr hp.isSemiformula
  apply (nativeRead_iff hP (piNative (a+1))).mpr
  have hQ : openedNative hP = ∀¹ openUnderBinder hp := by
    apply Bootstrapping.Semiformula.ext
    exact substs_all hp.isSemiformula.isUFormula
  rw [hQ]
  exact hf

theorem nativeRead_sigma_skip {n p v m a : M} (hp : IsSemiformula ℒₒᵣ n p)
    (h : NativeRead n p (1 ∷ v) m (piReaderCode a)) :
    NativeRead n p (1 ∷ v) m (sigmaReaderCode (a+1)) := by
  have hI := (nativeRead_iff hp (piNative a)).mp h
  apply (nativeRead_iff hp (sigmaNative (a+1))).mpr
  exact hI.replace (nativeIffSymm (tprovable_sigmaAt_drop (v:=1 ∷ v) a m (freshZero M) (by simp)))

theorem nativeRead_pi_skip {n p v m a : M} (hp : IsSemiformula ℒₒᵣ n p)
    (h : NativeRead n p (0 ∷ v) m (sigmaReaderCode a)) :
    NativeRead n p (0 ∷ v) m (piReaderCode (a+1)) := by
  have hI := (nativeRead_iff hp (sigmaNative a)).mp h
  apply (nativeRead_iff hp (piNative (a+1))).mpr
  exact hI.replace (nativeIffSymm (tprovable_piAt_drop (v:=0 ∷ v) a m (freshZero M) (by simp)))

end TruthLib.RigidityArithmeticUpper.SatBlock
