import Foundation.FirstOrder.Arithmetic.Exponential.Bit

/-! Binary codes of initial segments of a possibly external predicate. -/

namespace TruthLib.Arithmetic.LocalCoding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- For every internal bound there is a code agreeing below it. No definability,
typing or constraint on the higher bits is required. -/
def LocallyCoded {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (T : M → Prop) : Prop :=
  ∀ b : M, ∃ d : M, ∀ i < b, i ∈ d ↔ T i

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- A canonical bounded trace of an arbitrary, possibly external,
predicate. Its remaining bits vanish by the exponential bound. -/
def Table (T : M → Prop) (b d : M) : Prop :=
  d < Exp.exp b ∧ ∀ i < b, i ∈ d ↔ T i

theorem table_unique {T : M → Prop} (h : LocallyCoded T) (b : M) :
    ∃! d : M, Table T b d := by
  obtain ⟨z,hz⟩ := h b
  have hz' : 𝚺ᴬ₁-Predicate (fun i : M => i ∈ z) := by definability
  obtain ⟨d,⟨hd,he⟩,hu⟩ := finset_comprehension_exists_unique hz' b
  refine ⟨d,⟨hd,fun i hi => (he i hi).trans (hz i hi)⟩,?_⟩
  intro t ht
  exact hu t ⟨ht.1,fun i hi => (ht.2 i hi).trans (hz i hi).symm⟩

theorem Table.exact {T : M → Prop} {b d : M} (h : Table T b d) (i : M) :
    i ∈ d ↔ i < b ∧ T i := by
  constructor
  · intro hi
    have hi' : i < b := exp_monotone.mp (lt_of_le_of_lt (exp_le_of_mem hi) h.1)
    exact ⟨hi',(h.2 i hi').mp hi⟩
  · rintro ⟨hi,hT⟩
    exact (h.2 i hi).mpr hT

/-- The code is the same for any two predicates agreeing below the
bound; this step uses no agreement at or above the bound. -/
theorem Table.agrees_iff {T U : M → Prop} {b d : M} (h : Table T b d) :
    Table U b d ↔ ∀ i < b, T i ↔ U i := by
  exact ⟨fun g i hi => (h.2 i hi).symm.trans (g.2 i hi),
    fun g => ⟨h.1,fun i hi => (h.2 i hi).trans (g i hi)⟩⟩

end TruthLib.Arithmetic.LocalCoding
