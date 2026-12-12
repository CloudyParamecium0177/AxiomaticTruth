import Foundation.FirstOrder.Arithmetic.PeanoMinus.Basic

/-! # Minimization below a standard witness
This is external finite search; its predicate is arbitrary and need not be
arithmetically definable. In particular no induction over DEF is used. -/

namespace PropSnd.Definability
open LO LO.FirstOrder LO.FirstOrder.Arithmetic

variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔⁻]

/-- Every element below a standard bound is itself standard. -/
theorem standard_of_le_natCast (n : ℕ) (x : M) (h : x ≤ (n : M)) :
    ∃ m : ℕ, x = (m : M) :=
  eq_nat_of_le_nat h

/-- An arbitrary predicate on a model with a standard witness has a least
witness, which is standard. This applies even to predicates using an external
truth or definability relation. -/
theorem standard_minimum_of_standard_witness (P : M → Prop)
    (h : ∃ n : ℕ, P (n : M)) :
    ∃ n : ℕ, P (n : M) ∧ ∀ x : M, P x → (n : M) ≤ x := by
  classical
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  intro x hx
  by_contra hle
  have hlt : x < (Nat.find h : M) := lt_of_not_ge hle
  obtain ⟨m, rfl⟩ := standard_of_le_natCast _ _ hlt.le
  have hnm : Nat.find h ≤ m := Nat.find_min' h hx
  exact hle (by exact_mod_cast hnm)

end PropSnd.Definability
