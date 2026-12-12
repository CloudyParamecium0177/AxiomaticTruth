import TruthLib.RigidityArithmeticUpperCutTableSeedProduct
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open SatBlock InternalPrefix.Merge.Normalize
open TruthLib.RigidityFullReflection

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
set_option maxHeartbeats 900000
set_option maxRecDepth 1600
set_option linter.style.haveILetI false
open Filter
local notation "𝒰" => hyperfilter ℕ
attribute [local instance] seedRawStr seedRawEq seedOps

theorem seed_los_arith {n : ℕ} (φ : ArithmeticSemisentence n) (v : Fin n → ℕ → M) :
    ((SeedExt M) ⊧/(seedMk ∘ v) φ) ↔ ∀ᶠ k in 𝒰, (M ⊧/(fun i => v i k) φ) := by
  letI := fixedSatStructure (seedQ (M:=M))
  refine (eval_lift fixedSatInclusion (fixedSatStructure_reduct (seedQ (M:=M))) φ _).symm.trans
    ((seed_los (FirstOrder.Semiformula.lMap fixedSatInclusion φ) v).trans ?_)
  apply eventually_congr
  apply Eventually.of_forall
  intro k
  letI := fixedSatStructure (seedRelation (M:=M) k)
  exact eval_lift fixedSatInclusion (fixedSatStructure_reduct (seedRelation k)) φ _

theorem seed_models (φ : ArithmeticSentence) :
    (SeedExt M)↓[ℒₒᵣ] ⊧ φ ↔ M↓[ℒₒᵣ] ⊧ φ := by
  simpa [models_iff,Matrix.empty_eq] using seed_los_arith φ (![] : Fin 0 → ℕ → M)

theorem seed_pa : (SeedExt M)↓[ℒₒᵣ] ⊧* 𝗣𝗔 := by
  exact ⟨fun φ h => (seed_models φ).mpr ((models_theory_iff.mp (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔)) φ h)⟩

attribute [local instance] seed_pa

theorem seed_expanded_induction :
    letI := fixedSatStructure (seedQ (M:=M))
    (SeedExt M)↓[FixedSatLanguage] ⊧* InductionScheme FixedSatLanguage (fun _ => True) := by
  letI := fixedSatStructure (seedQ (M:=M))
  refine ⟨?_⟩
  intro φ hφ
  rw [models_iff]
  have h := seed_los φ (![] : Fin 0 → ℕ → M)
  simp only [Matrix.empty_eq] at h
  apply h.mpr
  apply Eventually.of_forall
  intro k
  letI := fixedSatStructure (seedRelation (M:=M) k)
  exact models_iff.mp ((models_theory_iff.mp (seed_induction k)) φ hφ)

theorem seed_los_Q (v : ℕ → M) :
    seedQ (seedMk v) 0 ↔ ∀ᶠ k in 𝒰, seedAccepted k (v k) := by
  have h := seed_los seedAtom ![v]
  simp only [Matrix.comp_vecCons'',Matrix.empty_eq] at h
  exact h

theorem seed_big (l : ℕ) :
    (l : SeedExt M) ≤ seedMk (fun k : ℕ => (k:M)) := by
  have h := seed_los_arith (“x. ↑l ≤ x” : ArithmeticSemisentence 1) ![fun k : ℕ => (k:M)]
  have he : ∀ᶠ (k : ℕ) in 𝒰, (l:M) ≤ (k:M) :=
    ((eventually_ge_atTop l).filter_mono Nat.hyperfilter_le_atTop).mono
      fun _ hk => Nat.cast_le.mpr hk
  simpa [FirstOrder.Semiformula.Evalb,Arithmetic.numeral_eq_natCast] using h.mpr
    (by simpa [FirstOrder.Semiformula.Evalb,Arithmetic.numeral_eq_natCast] using he)

end TruthLib.RigidityArithmeticUpper.CutLanguage
