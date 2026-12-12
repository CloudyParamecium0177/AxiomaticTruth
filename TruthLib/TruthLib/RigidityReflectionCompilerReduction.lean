import TruthLib.RigidityReflectionCertificates
import Foundation.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.Bounded
import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.CraigTrick

/-! Precise reduction of recursive enumerability to a uniform, external
bounded-matrix compiler. It does not assert that the opaque choices of
proofMatrix are effectively selected. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

abbrev MatrixCompiler (f : ℕ → ℕ) : Prop :=
  Computable f ∧ ∀ n : ℕ, ∀ d p : ℕ,
    Proof (stage n) d p ↔ ∃ w : ℕ, BoundedSatisfied (matrixToVec ![w,d,p]) (f n)

private theorem HFS3_nat (a b c : ℕ) :
    matrixToVec ![a,b,c] = Nat.pair a (Nat.pair b (Nat.pair c 0 + 1) + 1) + 1 := by
  simp [matrixToVec_succ, adjoin_def, nat_pair_eq, Matrix.vecHead, Matrix.vecTail]

theorem re_of_matrixCompiler {f : ℕ → ℕ} (hf : MatrixCompiler f) :
    REPred (· ∈ omega.theory) := by
  have hre : REPred (fun p : ℕ => BoundedSatisfied (π₁ p) (π₂ p)) :=
    rePred_iff_sigma1.mpr (by definability)
  let pack : ((ℕ × ℕ) × ℕ) × ℕ → ℕ := fun x =>
    Nat.pair (Nat.pair x.2 (Nat.pair x.1.2 (Nat.pair x.1.1.1 0 + 1) + 1) + 1) (f x.1.1.2)
  have hc : Computable pack := by
    have hq : Computable (fun x : ((ℕ×ℕ)×ℕ)×ℕ => f x.1.1.2) :=
      hf.1.comp ((Computable.snd.comp Computable.fst).comp Computable.fst)
    have hp : Computable (fun x : ((ℕ×ℕ)×ℕ)×ℕ =>
      Nat.pair x.2 (Nat.pair x.1.2 (Nat.pair x.1.1.1 0 + 1) + 1) + 1) :=
      (show Primrec (fun x : ((ℕ×ℕ)×ℕ)×ℕ =>
        Nat.pair x.2 (Nat.pair x.1.2 (Nat.pair x.1.1.1 0 + 1) + 1) + 1) from by primrec).to_comp
    have hpair : Computable (fun z : ℕ × ℕ => Nat.pair z.1 z.2) :=
      (show Primrec (fun z : ℕ × ℕ => Nat.pair z.1 z.2) from by primrec).to_comp
    exact hpair.comp (hp.pair hq)
  have rr := ((hre.comp hc).projection.projection.projection)
  have hr : REPred (fun p : ℕ => ∃ n d w : ℕ, BoundedSatisfied (matrixToVec ![w,d,p]) (f n)) := by
    apply rr.of_eq
    intro p
    simp [pack, ← nat_pair_eq, adjoin_def]
  exact (hr.comp Computable.encode).of_eq fun σ => by
    change (∃ n d w : ℕ, BoundedSatisfied (matrixToVec ![w,d,Encodable.encode σ]) (f n)) ↔ omega ⊢ σ
    simp only [← (hf.2 _ _ _), ← Sentence.quote_eq_encode_nat]
    rw [proves_omega_iff]
    apply exists_congr
    intro n
    change Provable (stage n) (⌜σ⌝ : ℕ) ↔ stage n ⊢ σ
    simp


/-- Code of the exact positive formula of the stage proof predicate.
Keeping this code, rather than a bounded normal form, avoids requiring a
uniform effective choice of prenex certificates. -/
noncomputable def stageProvQuote (n : ℕ) : ℕ :=
  ⌜(provable (stage n)).val⌝

theorem PA_checks_stage_instance (n p : ℕ) :
    Provable (stage n) p ↔ Provable 𝗣𝗔 (Arithmetic.substNumeral (stageProvQuote n) p) := by
  have he : Arithmetic.substNumeral (stageProvQuote n) p =
      ⌜((provable (stage n)).val ⇜ fun _ => (↑p : Semiterm ℒₒᵣ Empty 0))⌝ := by
    simpa [stageProvQuote, Arithmetic.substNumeral, Arithmetic.substNumerals, Matrix.fun_eq_vec_one]
      using Arithmetic.substNumerals_app_quote (V := ℕ) (provable (stage n)).val ![p]
  rw [he]
  have hv := (Provable.defined (V := ℕ) (T := stage n)).df (v := ![p])
  exact hv.symm.trans <| by
    have ht := sigma_one_completeness_iff_param (T := 𝗣𝗔)
      (provable (stage n)).sigma_prop (e := ![p])
    simpa using ht

/-- If the original stage provability formula codes can be generated
effectively, a single ordinary PA proof search suffices to recognize the
union's theorems. This is a standard-model computability reduction, not
yet a PA-internal correspondence for nonstandard stage numbers. -/
theorem re_of_stageProvQuote_computable (hc : Computable stageProvQuote) :
    REPred (· ∈ omega.theory) := by
  have hre : REPred (fun p : ℕ => Provable 𝗣𝗔 (Arithmetic.substNumeral (π₂ p) (π₁ p))) :=
    rePred_iff_sigma1.mpr (by definability)
  have pack : Computable (fun z : ℕ × ℕ => Nat.pair z.1 (stageProvQuote z.2)) := by
    have hpair : Computable (fun z : ℕ × ℕ => Nat.pair z.1 z.2) :=
      (show Primrec (fun z : ℕ × ℕ => Nat.pair z.1 z.2) from by primrec).to_comp
    exact hpair.comp (Computable.fst.pair (hc.comp Computable.snd))
  have hr : REPred (fun p : ℕ => ∃ n : ℕ, Provable (stage n) p) := by
    apply (hre.comp pack).projection.of_eq
    intro p
    simp [← nat_pair_eq, PA_checks_stage_instance]
  exact (hr.comp Computable.encode).of_eq fun σ => by
    change (∃ n : ℕ, Provable (stage n) (Encodable.encode σ)) ↔ omega ⊢ σ
    simp [← Sentence.quote_eq_encode_nat, proves_omega_iff]

end TruthLib.RigidityFullReflection
