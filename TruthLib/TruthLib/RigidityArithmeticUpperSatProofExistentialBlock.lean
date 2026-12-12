import TruthLib.RigidityArithmeticUpperSatProofGuard

/-! Exact existential block rules for the standard-arity guard frame.
The constituent native formula code is arbitrary. This module does
not replace or purport to compress the nonstandard-length bounded
prefix that occurs as data in the Sat_a compiler. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem native_neg_exsItr {n k : ℕ} (P : Bootstrapping.Semiformula M ℒₒᵣ (n+k)) :
    (∼(∃¹^[k] P)) = ∀¹^[k] (∼P) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [exsItr_succ,allItr_succ,ih]; simp

theorem tprovable_exsItr_of_assignment {k : ℕ} (P : Bootstrapping.Semiformula M ℒₒᵣ (0+k))
    (w : Bootstrapping.SemitermVec M ℒₒᵣ (0+k) 0) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ P.subst w 🡒 (∃¹^[k] P) := by
  have h := TProof.allItr_specialize (T := (𝗣𝗔 : ArithmeticTheory)) (∼P) w
  rw [←native_neg_exsItr, Bootstrapping.Semiformula.substs_neg] at h
  generalize (∃¹^[k] P) = X at h ⊢
  generalize P.subst w = Y at h ⊢
  cl_prover [h]

private theorem semiformula_shift_iterate_neg_eq {n : ℕ} (k : ℕ) (Q : Bootstrapping.Semiformula M ℒₒᵣ n) :
    (Bootstrapping.Semiformula.shift^[k] (∼Q)) = ∼(Bootstrapping.Semiformula.shift^[k] Q) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,
      Bootstrapping.Semiformula.shift_neg]

theorem tprovable_exsItr_imp_of_free {k : ℕ} {P : Bootstrapping.Semiformula M ℒₒᵣ (0+k)}
    {R : Formula M ℒₒᵣ}
    (h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      ((Bootstrapping.Semiformula.shift^[k] P).subst
        (fun i => Bootstrapping.Semiterm.fvar (i:M))) 🡒 Bootstrapping.Semiformula.shift^[k] R) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (∃¹^[k] P) 🡒 R := by
  have hN : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ Bootstrapping.Semiformula.shift^[k] (∼R) 🡒
      ((Bootstrapping.Semiformula.shift^[k] (∼P)).subst (fun i => Bootstrapping.Semiterm.fvar (i:M))) := by
    simp only [semiformula_shift_iterate_neg_eq,Bootstrapping.Semiformula.substs_neg]
    generalize ((Bootstrapping.Semiformula.shift^[k] P).subst
        (fun i => Bootstrapping.Semiterm.fvar (i:M))) = X at h ⊢
    generalize Bootstrapping.Semiformula.shift^[k] R = Y at h ⊢
    cl_prover [h]
  have h' := TProof.allItr_generalize_imp hN
  rw [←native_neg_exsItr] at h'
  generalize (∃¹^[k] P) = X at h' ⊢
  generalize R = Y at h' ⊢
  cl_prover [h']

end TruthLib.RigidityArithmeticUpper.SatBlock
