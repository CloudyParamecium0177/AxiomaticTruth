import TruthLib.RigidityArithmeticUpperTowerCoding
import TruthLib.RigidityPortableDefinedPredicate
import TruthLib.Arithmetic.LocalCoding

/-! Compatibility names for the arithmetic query bounds. -/
namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open ATPortableBounded
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : ℕ}

theorem term_uniform_bound (t : ATPortableBounded.Term n) (B : M)
    (e : Fin n → M) (h : ∀ i, e i ≤ B) : t.val e ≤ t.val (fun _ => B) :=
  TruthLib.Arithmetic.LocalCoding.term_uniform_bound t B e h

theorem finite_tuple_bound (e : Fin n → M) : ∃ B, ∀ i, e i ≤ B :=
  TruthLib.Arithmetic.LocalCoding.finite_tuple_bound e

/-- A single limit-model bound for all predicate calls made by
a fixed bounded formula on the entire indicated parameter box. -/
theorem query_bound (p : PredFormula n) (B : M) :
    ∃ R : M, ∀ T U : M → Prop, (∀ x < R, T x ↔ U x) →
      ∀ e : Fin n → M, (∀ i, e i ≤ B) → (p.holds T e ↔ p.holds U e) :=
  TruthLib.Arithmetic.LocalCoding.query_bound p B

end TruthLib.RigidityArithmeticUpper.Tower
