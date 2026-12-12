import TruthLib.Arithmetic.LocalCoding.Basic
import AlphaCentauri.ToFoundation.FirstOrder.Hierarchy

/-!
# Canonical tables for arithmetic definitions with parameters

The formula is a standard Foundation formula, of arbitrary arithmetic complexity.
The argument, parameters and table length belong to the model and may be nonstandard.
No induction in an expanded language is used. This is an application of the
hierarchy lemma and bounded comprehension; the base table API stays independent of
AlphaCentauri.
-/

namespace TruthLib.Arithmetic.LocalCoding

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem table_of_formula {ξ : Type*} (φ : ArithmeticSemiformula ξ 1) (p : ξ → M) (b : M) :
    ∃! d : M, Table (fun i => φ.Eval ![i] p) b d := by
  obtain ⟨j, hj⟩ := Bounding.Hierarchy.exists_level ℬ[<, ℒₒᵣ] φ
  have : Fact (1 ≤ j+1) := ⟨by omega⟩
  exact finset_comprehension_exists_unique (m := j+1)
    (Bounding.definablePred_of_hierarchy ((hj 𝚺).mono (Nat.le_succ j)) p) b

theorem table_of_definable (P : M → Prop) [hp : Language.DefinablePred ℒₒᵣ P] (b : M) :
    ∃! d : M, Table P b d := by
  obtain ⟨φ, hφ⟩ := hp
  have he : (fun i => φ.Eval ![i] id) = P :=
    funext fun i => propext (hφ ![i])
  rw [← he]
  exact table_of_formula φ id b

theorem locallyCoded_of_definable (P : M → Prop) [Language.DefinablePred ℒₒᵣ P] :
    LocallyCoded P := by
  intro b
  obtain ⟨d,h,_⟩ := table_of_definable P b
  exact ⟨d,h.2⟩

end TruthLib.Arithmetic.LocalCoding
