import TruthLib.EAStrings

/-! The row offset is measured from the low bit (the layout of packedTable).
These lemmas concern the read side only: no assertion that parsing terminates. -/
namespace TruthLib.EAStrings
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- A row is uniquely recovered as a payload, without its padding marker.
Works also for width zero, offset zero, or a nonstandard offset. -/
theorem packed_interval_unique (table offset width : V) :
    ∃! p : V, p < Exp.exp width ∧
      ∀ i < width, (i ∈ p ↔ offset + i ∈ table) := by
  have hd : 𝚺ᴬ₀.DefinablePred (fun i : V ↦ offset + i ∈ table) := by definability
  obtain ⟨p, hp, hb⟩ := EA.finset_comprehension hd width
  refine ⟨p, ⟨hp, hb⟩, ?_⟩
  rintro q ⟨hq, hc⟩
  apply EA.mem_ext
  intro i
  by_cases hi : i < width
  · exact (hc i hi).trans (hb i hi).symm
  · have hge : Exp.exp width ≤ Exp.exp i := EA.exp_monotone_le.mpr (le_of_not_gt hi)
    exact iff_of_false
      (fun h => hq.not_ge (hge.trans (EA.exp_le_of_mem h)))
      (fun h => hp.not_ge (hge.trans (EA.exp_le_of_mem h)))

/-- Table creation followed by row lookup recovers all original row bits.
There is one table for all internal rows, not one table per standard index. -/
theorem packedTable_readback {P : V → Prop} (hP : 𝚺ᴬ₀.DefinablePred P)
    (rows width : V) :
    ∃ t : V, 0 < t ∧ log t = rows * width ∧ t < Exp.exp (rows * width + 1) ∧
      ∀ r < rows, ∃ p < Exp.exp width, ∀ i < width,
        (i ∈ p ↔ r * width + i ∈ t) ∧ (i ∈ p ↔ P (r * width + i)) := by
  obtain ⟨t, ht, hl, hb, hread⟩ := packedTable hP rows width
  refine ⟨t, ht, hl, hb, ?_⟩
  intro r hr
  obtain ⟨p, ⟨hp, hi⟩, _⟩ := packed_interval_unique t (r * width) width
  exact ⟨p, hp, fun i h => ⟨hi i h, (hi i h).trans (hread r hr i h)⟩⟩

end TruthLib.EAStrings
