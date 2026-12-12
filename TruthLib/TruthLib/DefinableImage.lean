import AlphaCentauri.ToFoundation.FirstOrder.Model.DefinableElement
import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Model.Basic

/-! Transfer unique parameter-free definitions along elementary embeddings. -/
namespace TruthLib.Nonprime
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Semiformula
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M N : Type} [ORingStructure M] [ORingStructure N]

private theorem map_single (e : M ≼ₑ[ℒₒᵣ] N) (θ : ArithmeticSemisentence 1) (a : M) :
    N ⊧/![e a] θ ↔ M ⊧/![a] θ := by
  simpa [eval_emb, Matrix.comp_vecCons'', Matrix.empty_eq] using
    e.isElementary (φ := Rewriting.emb θ) trivial ![a] (fun _ ↦ a)

/-- The elementary image of a pointwise definable model is the entire
parameter-free definable part of the target, independently of PA. -/
theorem range_eq_definable_of_pointwise (e : M ≼ₑ[ℒₒᵣ] N)
    (hall : ∀ a : M, a ∈ definableElements ℒₒᵣ M) :
    Set.range e = definableElements ℒₒᵣ N := by
  let _ : M ≡ₑ[ℒₒᵣ] N := Tarski.Structure.ElementaryEquiv.of_elementarySubstructure e
  ext b
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨θ, hθ⟩ := mem_definableElements_iff.mp (hall a)
    have he : N ⊧/![e a] θ := (map_single e θ a).mpr ((hθ a).mpr rfl)
    obtain ⟨c, _, hu⟩ := (Tarski.Structure.ElementaryEquiv.existsUnique_iff (N := N) θ).mp
      ⟨a, (hθ a).mpr rfl, fun x hx ↦ (hθ x).mp hx⟩
    exact mem_definableElements_iff.mpr ⟨θ, fun x ↦
      ⟨fun hx ↦ (hu x hx).trans (hu (e a) he).symm, fun h ↦ h.symm ▸ he⟩⟩
  · intro hb
    obtain ⟨θ, hθ⟩ := mem_definableElements_iff.mp hb
    obtain ⟨a, ha, _⟩ := (Tarski.Structure.ElementaryEquiv.existsUnique_iff (M := M) θ).mpr
      ⟨b, (hθ b).mpr rfl, fun x hx ↦ (hθ x).mp hx⟩
    exact ⟨a, (hθ (e a)).mp ((map_single e θ a).mpr ha)⟩

/-- An elementary self-map fixes an element whose complete singleton
definition is already a parameter-free formula. -/
theorem fixes_definable (e : M ≼ₑ[ℒₒᵣ] M) {a : M}
    (ha : a ∈ definableElements ℒₒᵣ M) : e a = a := by
  obtain ⟨θ, hθ⟩ := mem_definableElements_iff.mp ha
  exact (hθ _).mp ((map_single e θ a).mpr ((hθ _).mpr rfl))


end TruthLib.Nonprime
