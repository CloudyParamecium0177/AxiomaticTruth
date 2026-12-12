import TruthLib.RigidityArithmeticUpperSatProofReadOpen

/-! An existential guard discharge for the actual raw decoding formula. The environment is an object witness, not a presumed source tuple numeral. -/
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

theorem tprovable_guarded_formula {A : Formula M ℒₒᵣ}
    {G P : Bootstrapping.Semiformula M ℒₒᵣ 1}
    (hg : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ ∃¹ G)
    (h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ G.free 🡒 (A.shift 🡘 P.free)) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ A 🡘 ∃¹ (G ⋏ P) := by
  have hR : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (∃¹ (G ⋏ P)) 🡒 A := by
    apply TProof.exs_imp_of_free
    rw [Bootstrapping.Semiformula.free_and]
    generalize G.free = X at h ⊢
    generalize P.free = Y at h ⊢
    generalize A.shift = Z at h ⊢
    cl_prover [h]
  have hF : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (∃¹ G) 🡒 A 🡒 ∃¹ (G ⋏ P) := by
    apply TProof.exs_imp_of_free
    rw [Bootstrapping.Semiformula.shift_imp,Bootstrapping.Semiformula.shift_exs]
    have hi : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (G ⋏ P).free 🡒 ∃¹ (G ⋏ P).shift :=
      tprovable_exsItr_of_assignment (k:=1) (G ⋏ P).shift ![freshZero M]
    rw [Bootstrapping.Semiformula.free_and] at hi
    generalize (∃¹ (G ⋏ P).shift) = Q at hi ⊢
    generalize G.free = X at h hi ⊢
    generalize P.free = Y at h hi
    generalize A.shift = Z at h ⊢
    cl_prover [h,hi]
  have hA := hF ⨀ hg
  generalize (∃¹ (G ⋏ P)) = X at hR hA ⊢
  cl_prover [hR,hA]

theorem tprovable_shiftedDecode_length (n : M) (e : Term M ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeDecode e (assignment n).shift 🡒 nativeLengthAt n e := by
  apply tprovable_nativeDecode_length_of
  simpa [nativeAssignmentLength,Bootstrapping.Semiformula.shift_substs,typed_quote_shift,
    Matrix.vecHead,Matrix.vecTail] using TProof.shift! (tprovable_nativeAssignmentLength n)

noncomputable def satWitness (a p : M) : Bootstrapping.Semiformula M ℒₒᵣ 1 :=
  (satSemiformula a).subst ![𝕹 p,Bootstrapping.Semiterm.bvar 0]

theorem satWitness_free (a p : M) :
    (satWitness a p).free = nativeSatAt a p (freshZero M) := by
  have hs : (satSemiformula a).shift = satSemiformula a := by
    apply Bootstrapping.Semiformula.ext
    exact (satCode_closed a).shift_eq
  simp [satWitness,nativeSatAt,Bootstrapping.Semiformula.free,Bootstrapping.Semiformula.shift_substs,
    Bootstrapping.Semiformula.substs_substs,hs,Matrix.vecHead,Matrix.vecTail,freshZero]

end TruthLib.RigidityArithmeticUpper.SatBlock
