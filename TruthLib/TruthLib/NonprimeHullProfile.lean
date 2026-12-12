import TruthLib.DefinableImage
import TruthLib.NonprimeCofinalHull

/-! Once Tarski–Vaught has been verified, the original pointwise definable
model supplies precisely the definable elements of the cut. The extra point
is included because its bound lies in the image. -/
namespace TruthLib.Nonprime
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open TruthLib.DefinableElements
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {K N : Type} [ORingStructure K] [ORingStructure N]
  [N↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem hull_cofinal_and_proper (e : K ≼ₑ[ℒₒᵣ] N)
    (pointwise : ∀ x : K, x ∈ definableElements ℒₒᵣ K)
    (elementary : IsElementary (fun {_} _ ↦ True) (imageHull e.emb).endExtension.emb)
    {a : N} {b : K} (below : a < e b) (extra : ∀ k : K, a ≠ e k) :
    let H := (imageHull e.emb).carrier
    (∀ x : H, ∃ y ∈ definableElements ℒₒᵣ H, x < y) ∧
      ∃ x : H, x ∉ definableElements ℒₒᵣ H := by
  dsimp only
  let f := imageHullFactorElementary e elementary
  have range := range_eq_definable_of_pointwise f pointwise
  constructor
  · intro x
    obtain ⟨k, hk⟩ := x.2
    refine ⟨f k, ?_, hk⟩
    exact range ▸ (show f k ∈ Set.range f from ⟨k, rfl⟩)
  · refine ⟨⟨a, ⟨b, below⟩⟩, ?_⟩
    intro h
    obtain ⟨k, hk⟩ := range.symm ▸ h
    exact extra k (congrArg Subtype.val hk).symm

end TruthLib.Nonprime
