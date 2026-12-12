import TruthLib.EATruth

namespace TruthLib.PublicExamples
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open EATruth
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem no_satisfaction_iff :
    (¬ ∃ D : V → V → Prop, TypedCanonicalCS D) ↔
    (∀ b : Bool, ¬∃ T : V → Prop, RawCT b T) := by
  fail_if_success
    have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔 := inferInstance
  exact ⟨fun h b ex => h ((expansion_iff b).mp ex),
    fun h ex => h true ((expansion_iff true).mpr ex)⟩
#print axioms EATruth.truth_satisfaction


open EACanonicalDenseRead EAFixedGraphDisquotation

/-- One total table can serve both witness conventions, and interpreting
it only needs its dense readings. The right side does not type the table. -/
theorem dense_table_both_ways :
    (∀ b, ∃ T : V → Prop, RawCT b T) ↔
     ∃ D : V → V → Prop, RawCS (read D) wordValue densePut := by
  constructor
  · intro h
    obtain ⟨D,hd⟩ := (expansion_iff false).mp (h false)
    exact ⟨D,hd.clauses.toRawCS⟩
  · rintro ⟨D,hD⟩ b
    exact ⟨_,canonical_to_truth b ((canonical_iff_dense D).mpr hD)⟩

#print axioms dense_table_both_ways
#print axioms no_satisfaction_iff
end TruthLib.PublicExamples
