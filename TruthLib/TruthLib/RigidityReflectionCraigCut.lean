import TruthLib.RigidityReflectionRawStage
import Foundation.FirstOrder.Incompleteness.Second

/-! A separate native Craig numbering of the unrestricted reflection axiom union. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

theorem PA_checks_stage_prop (n : ℕ) (σ : Proposition ℒₒᵣ) :
    (∃ r ∈ stage n, σ = r) ↔ Provable 𝗣𝗔 (Arithmetic.substNumeral (stageCodes n).1 ⌜σ⌝) := by
  have hc : (stageCodes n).1 = (⌜(stage n).Δ₁ch.sigma.val⌝ : ℕ) := rfl
  rw [hc]
  have he : Arithmetic.substNumeral (⌜(stage n).Δ₁ch.sigma.val⌝ : ℕ) (⌜σ⌝ : ℕ) =
      ⌜((stage n).Δ₁ch.sigma.val ⇜ fun _ =>
        (↑(⌜σ⌝ : ℕ) : Semiterm ℒₒᵣ Empty 0))⌝ := by
    simpa [Arithmetic.substNumeral, Arithmetic.substNumerals, Matrix.fun_eq_vec_one]
      using Arithmetic.substNumerals_app_quote (V := ℕ) (stage n).Δ₁ch.sigma.val ![⌜σ⌝]
  rw [he]
  have hm := (inferInstance : (stage n).Δ₁).mem_iff σ
  have ht := sigma_one_completeness_iff_param (T := 𝗣𝗔)
    (stage n).Δ₁ch.sigma.sigma_prop (e := ![⌜σ⌝])
  exact hm.symm.trans (by simpa using ht)

theorem PA_checks_stage_axiom (n : ℕ) (σ : ArithmeticSentence) :
    σ ∈ stage n ↔ Provable 𝗣𝗔 (Arithmetic.substNumeral (stageCodes n).1 ⌜σ⌝) := by
  simpa [Sentence.quote_def] using PA_checks_stage_prop n (σ : Proposition ℒₒᵣ)

theorem omega_axioms_re : REPred (· ∈ omega) := by
  have hre : REPred (fun p : ℕ => Provable 𝗣𝗔 (Arithmetic.substNumeral (π₂ p) (π₁ p))) :=
    rePred_iff_sigma1.mpr (by definability)
  let pack : ℕ × ℕ → ℕ := fun z => Nat.pair z.1 (stageCodes z.2).1
  have hpair : Computable (fun z : ℕ × ℕ => Nat.pair z.1 z.2) :=
    (show Primrec (fun z : ℕ × ℕ => Nat.pair z.1 z.2) from by primrec).to_comp
  have hc : Computable pack := hpair.comp
    (Computable.fst.pair (Computable.fst.comp (stageCodes_computable.comp Computable.snd)))
  have h := (hre.comp hc).projection.comp (Computable.encode :
    Computable (Encodable.encode : ArithmeticSentence → ℕ))
  exact h.of_eq fun σ => by
    simp [pack, ← nat_pair_eq, ← Sentence.quote_eq_encode_nat, ← PA_checks_stage_axiom, mem_omega]

instance : omega.RE := ⟨omega_axioms_re⟩
noncomputable abbrev omegaCraig : ArithmeticTheory := omega.craig

theorem proves_omegaCraig (σ : ArithmeticSentence) : omegaCraig ⊢ σ ↔ omega ⊢ σ :=
  ⟨fun h => WeakerThan.pbl h, fun h => WeakerThan.pbl h⟩

noncomputable def craigProofMatrix : ℬ[<, ℒₒᵣ].Semisentence 3 :=
  (ISigma1.exists_matrix_provable (proof omegaCraig).sigma.sigma_prop).choose

theorem craig_proof_iff_matrix {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (d p : M) :
    Proof omegaCraig d p ↔ ∃ w, M ⊧/![w,d,p] craigProofMatrix.val := by
  have h := (ISigma1.exists_matrix_provable (proof omegaCraig).sigma.sigma_prop).choose_spec
  have hs := models_iff_of_provable_iff h M (![d,p] : Fin 2 → M)
  rw [Semiformula.eval_ex] at hs
  exact ((Proof.defined (V := M) (T := omegaCraig)).df (v := ![d,p])).symm.trans hs

end TruthLib.RigidityFullReflection
