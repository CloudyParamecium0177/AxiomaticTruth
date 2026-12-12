import TruthLib.RigidityFullReflectionStages
import Foundation.FirstOrder.Arithmetic.R0.Representation
import Foundation.FirstOrder.Arithmetic.ISigma1.Prenex

/-! Bounded computational witnesses for the exact pinned checker at each
fixed *external* reflection stage. The recognizer below is not claimed
primitive recursive jointly in the stage index. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

noncomputable def proofMatrix (n : ℕ) : ℬ[<, ℒₒᵣ].Semisentence 3 :=
  (ISigma1.exists_matrix_provable (proof (stage n)).sigma.sigma_prop).choose

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem proof_iff_matrix (n : ℕ) (d p : M) :
    Proof (stage n) d p ↔ ∃ w, M ⊧/![w,d,p] (proofMatrix n).val := by
  have h := (ISigma1.exists_matrix_provable (proof (stage n)).sigma.sigma_prop).choose_spec
  have hs := models_iff_of_provable_iff h M (![d,p] : Fin 2 → M)
  rw [Semiformula.eval_ex] at hs
  exact ((Proof.defined (V := M) (T := stage n)).df (v := ![d,p])).symm.trans hs

def cert (n : ℕ) (x : List.Vector ℕ 3) : Prop :=
  Semiformula.Eval x.get Empty.elim (proofMatrix n).val

theorem cert_primrec (n : ℕ) : PrimrecPred (cert n) :=
  delta0_primrec Empty.elim (Bounding.Hierarchy.zero_iff_bounded.mpr (proofMatrix n).bounded)


/-- Exact certificate completeness in the standard model for the
unrestricted union. The standard external index is a data field; this
theorem alone gives no uniform recursive verifier for that field. -/
theorem omega_iff_exists_cert (σ : ArithmeticSentence) :
    omega ⊢ σ ↔ ∃ n d w : ℕ, cert n (w ::ᵥ d ::ᵥ ⌜σ⌝ ::ᵥ List.Vector.nil) := by
  rw [proves_omega_iff]
  apply exists_congr
  intro n
  constructor
  · intro h
    have hp : Provable (stage n) (⌜σ⌝ : ℕ) := by simpa using h
    obtain ⟨d, hd⟩ := hp
    obtain ⟨w, hw⟩ := (proof_iff_matrix n d (⌜σ⌝ : ℕ)).mp hd
    exact ⟨d,w,by simpa [cert, List.Vector.cons_get] using hw⟩
  · rintro ⟨d,w,h⟩
    have hd := (proof_iff_matrix n d (⌜σ⌝ : ℕ)).mpr ⟨w, by
      simpa [cert, List.Vector.cons_get] using h⟩
    have hp : Provable (stage n) (⌜σ⌝ : ℕ) := ⟨d,hd⟩
    simpa using hp

end TruthLib.RigidityFullReflection
