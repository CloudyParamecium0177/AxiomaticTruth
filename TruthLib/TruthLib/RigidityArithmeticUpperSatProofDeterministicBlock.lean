import TruthLib.RigidityArithmeticUpperSatProofExistentialBlock
import TruthLib.RigidityArithmeticUpperSatProofMultiPoint

/-! An actual PA proof transformation removes a deterministic tuple
guard from an arbitrary native matrix. The size of the transition
frame is standard; the size of the supplied matrix is not. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def nativeFreshNames (k : ℕ) : Bootstrapping.SemitermVec M ℒₒᵣ k 0 :=
  fun i => Bootstrapping.Semiterm.fvar (i:M)

theorem tprovable_guarded_exs_block {k : ℕ} (G P : Bootstrapping.Semiformula M ℒₒᵣ (0+k))
    (v : Bootstrapping.SemitermVec M ℒₒᵣ (0+k) 0)
    (hFree : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      ((Bootstrapping.Semiformula.shift^[k] G).subst (nativeFreshNames (0+k))) 🡒
        pointEqualities (0+k) (nativeFreshNames (0+k)) (Bootstrapping.Semiterm.shift^[k] ⨟ v))
    (hGround : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ G.subst v) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (∃¹^[k] (G ⋏ P)) 🡘 P.subst v := by
  have h₁ := tprovable_point_equalities (Bootstrapping.Semiformula.shift^[k] P)
    (nativeFreshNames (0+k)) (Bootstrapping.Semiterm.shift^[k] ⨟ v)
  have fwd : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (∃¹^[k] (G ⋏ P)) 🡒 P.subst v := by
    apply tprovable_exsItr_imp_of_free
    change (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      ((Bootstrapping.Semiformula.shift^[k] (G ⋏ P)).subst (nativeFreshNames (0+k))) 🡒 _
    rw [Bootstrapping.Semiformula.shift_iterate_and,Bootstrapping.Semiformula.substs_and,
      Bootstrapping.Semiformula.shift_iterate_subst]
    generalize ((Bootstrapping.Semiformula.shift^[k] G).subst (nativeFreshNames (0+k))) = A at hFree ⊢
    generalize ((Bootstrapping.Semiformula.shift^[k] P).subst (nativeFreshNames (0+k))) = B at h₁ ⊢
    generalize ((Bootstrapping.Semiformula.shift^[k] P).subst (Bootstrapping.Semiterm.shift^[k] ⨟ v)) = C at h₁ ⊢
    generalize pointEqualities (0+k) (nativeFreshNames (0+k)) (Bootstrapping.Semiterm.shift^[k] ⨟ v) = E at hFree h₁
    cl_prover [hFree,h₁]
  have rev := tprovable_exsItr_of_assignment (G ⋏ P) v
  rw [Bootstrapping.Semiformula.substs_and] at rev
  generalize (∃¹^[k] (G ⋏ P)) = X at fwd rev ⊢
  generalize P.subst v = Y at fwd rev ⊢
  generalize G.subst v = Z at rev hGround
  cl_prover [fwd,rev,hGround]

end TruthLib.RigidityArithmeticUpper.SatBlock
