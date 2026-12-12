import AlphaCentauri.Model.DefinableElements
import TruthLib.DefinableImage

/-! The actual witness that a model with proper parameter-free definable
closure is not prime: its own elementary equivalent definable hull. -/
namespace TruthLib.Nonprime
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Semiformula
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M]
variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The definable hull is elementary equivalent to the model, yet the model
cannot embed elementarily into it if even one element is not definable. -/
theorem not_elementary_into_definable_hull {a : M}
    (ha : a ∉ definableElements ℒₒᵣ M) :
    IsEmpty (M ≼ₑ[ℒₒᵣ] definableElements ℒₒᵣ M) := by
  refine ⟨fun f ↦ ?_⟩
  let e := f.trans (definableClosure.elementarySubstructure (∅ : Set M))
  have hmem : e a ∈ definableElements ℒₒᵣ M := (f a).2
  have he : e a = a := e.emb.toFun_inj (fixes_definable e hmem)
  exact ha (he ▸ hmem)

/-- A structure of PA with the same complete theory into which M does not
elementarily embed; this is the usual negation of primeness. -/
theorem nonprime_witness {a : M} (ha : a ∉ definableElements ℒₒᵣ M) :
    ∃ (K : Type) (_ : ORingStructure K), (M ≡ₑ[ℒₒᵣ] K) ∧
      IsEmpty (M ≼ₑ[ℒₒᵣ] K) := by
  refine ⟨definableElements ℒₒᵣ M, inferInstance, ?_, not_elementary_into_definable_hull ha⟩
  exact (Tarski.Structure.ElementaryEquiv.of_elementarySubstructure
    (definableClosure.elementarySubstructure (∅ : Set M))).symm

end TruthLib.Nonprime
