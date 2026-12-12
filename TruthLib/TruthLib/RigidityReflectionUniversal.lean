import TruthLib.RigidityReflectionCompilerReduction

/-! One fixed bounded witness matrix for all external reflection stages:
the stage provability-formula code is an input to the checker, not part of
its syntax. Neither recursive generation of that input nor a nonstandard
interpretation of the stage number is established here. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

noncomputable def universalTest : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “c p. ∃ q, !Arithmetic.ssnum q c p ∧ !(provable 𝗣𝗔) q”

noncomputable def universalMatrix : ℬ[<, ℒₒᵣ].Semisentence 3 :=
  (ISigma1.exists_matrix_provable universalTest.sigma_prop).choose

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem PACheck_iff_universalMatrix (c p : M) :
    Provable 𝗣𝗔 (Arithmetic.substNumeral c p) ↔
      ∃ w, M ⊧/![w,c,p] universalMatrix.val := by
  have h := (ISigma1.exists_matrix_provable universalTest.sigma_prop).choose_spec
  have hs := models_iff_of_provable_iff h M (![c,p] : Fin 2 → M)
  rw [Semiformula.eval_ex] at hs
  simpa [universalTest, universalMatrix] using hs

def universalCert (x : List.Vector ℕ 3) : Prop :=
  Semiformula.Eval x.get Empty.elim universalMatrix.val

theorem universalCert_primrec : PrimrecPred universalCert :=
  delta0_primrec Empty.elim (Bounding.Hierarchy.zero_iff_bounded.mpr universalMatrix.bounded)

theorem omega_iff_universalCert (σ : ArithmeticSentence) :
    omega ⊢ σ ↔ ∃ n w : ℕ,
      universalCert (w ::ᵥ stageProvQuote n ::ᵥ ⌜σ⌝ ::ᵥ List.Vector.nil) := by
  rw [proves_omega_iff]
  apply exists_congr
  intro n
  have hp := (PA_checks_stage_instance n (⌜σ⌝ : ℕ)).trans
    (PACheck_iff_universalMatrix (stageProvQuote n) (⌜σ⌝ : ℕ))
  simpa [universalCert, List.Vector.cons_get] using hp

end TruthLib.RigidityFullReflection
