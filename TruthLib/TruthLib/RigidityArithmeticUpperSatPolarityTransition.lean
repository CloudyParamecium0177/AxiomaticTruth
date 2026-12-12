import TruthLib.RigidityArithmeticUpperSatMergeInvariant

/-! Exact polarity flip interchanges the two reader transitions.
The statement uses actual native prefix codes and complete blocks. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem takeLast_flip (v k : M) : takeLast (flip v) k = flip (takeLast v k) := by
  induction v using adjoin_ISigma1.sigma1_succ_induction
  · definability
  · simp
  case adjoin t v ih =>
    simp only [flip_adjoin,takeLast_adjoin,flip_len]
    split_ifs <;> simp [ih]

theorem run_flip_exact {b b' v : M} (hbb : (b=0 ∧ b'=1) ∨ (b=1 ∧ b'=0)) (h : Bits v) :
    run b' (flip v) = run b v := by
  suffices ∀ v : M, Bits v → run b' (flip v) = run b v from this v h
  apply adjoin_ISigma1.pi1_succ_induction
  · definability
  · simp
  · intro t v ih hv
    obtain ⟨ht,hTail⟩ := (bits_adjoin _ _).mp hv
    rcases hbb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases ht with rfl | rfl <;> simp [ih hTail,flipBit]

theorem rest_flip_exact {b b' v : M} (hbb : (b=0 ∧ b'=1) ∨ (b=1 ∧ b'=0)) (h : Bits v) :
    rest b' (flip v) = flip (rest b v) := by
  rw [rest,rest,flip_len,run_flip_exact hbb h,takeLast_flip]

end TruthLib.RigidityArithmeticUpper.SatBlock
