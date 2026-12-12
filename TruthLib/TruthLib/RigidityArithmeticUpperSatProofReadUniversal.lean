import TruthLib.RigidityArithmeticUpperSatProofReadWitness

/-! Unconditional native proof of the assignment version of disquotation. The formula code, arity, and cutoff are internal, not natural numbers fixed in the metatheory. -/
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

theorem tprovable_sat_fresh {a n p : M} (hp : (ℒₒᵣ).IsSemisentence n p)
    (hr : SigmaPullback a n p) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (nativeDecWitness (assignment n)).free 🡒
      ((openedNative hp.isSemiformula).shift 🡘 (satWitness a p).free) := by
  rw [nativeDecWitness_free,satWitness_free]
  let c := π₁ (compile n p)
  have hV : View n c := (compile_stateView hp.isSemiformula).1
  have hc : NativeClosedView n c := (nativePair_compile hp).1.1
  have hR := (nativeRead_all (n:=n) (m:=π₂ c) (v:=π₁ c) (a:=a) hc hV.2.1 hV.1).1 hr.2
  have hQ := (nativeRead_iff hc.wrapped.isSemiformula (sigmaNative a)).mp hR
  have hNorm := TProof.shift! ((nativeOpenIff_typed hp.isSemiformula hc.wrapped.isSemiformula).mp
    (provable_native_compile_both hp).1)
  rw [Bootstrapping.Semiformula.shift_iff] at hNorm
  exact open_compose hNorm hQ
    (Entailment.C_trans (tprovable_shiftedDecode_length n (freshZero M))
      (tprovable_frontAt_length hr (freshZero M)))
    (tprovable_nativeSatAt_reader_imp a p (π₁ c) (π₂ c) (freshZero M))

/-- The free variables of this formula are precisely those needed
for the assignment term. The raw sequence itself is bound. -/
noncomputable def nativeSatAssignment (a n p : M) : Formula M ℒₒᵣ :=
  ∃¹ (nativeDecWitness (assignment n) ⋏ satWitness a p)

/-- Discharge the decoding guard: the output is an unconditional
biconditional with the literal Sat predicate on the decoded tuple. -/
theorem tprovable_satAssignment_all_arities {a n p : M} (hp : (ℒₒᵣ).IsSemisentence n p)
    (hr : SigmaPullback a n p) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      openedNative hp.isSemiformula 🡘 nativeSatAssignment a n p :=
  tprovable_guarded_formula (tprovable_decWitness (assignment n)) (tprovable_sat_fresh hp hr)

theorem provable_satAssignment_all_arities {a n p : M} (hp : (ℒₒᵣ).IsSemisentence n p)
    (hr : SigmaPullback a n p) :
    Provable (𝗣𝗔 : ArithmeticTheory)
      (iff ℒₒᵣ (subst ℒₒᵣ (fvarVec n) p) (nativeSatAssignment a n p).val) :=
  tprovable_iff_provable.mp (tprovable_satAssignment_all_arities hp hr)

end TruthLib.RigidityArithmeticUpper.SatBlock
