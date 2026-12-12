import TruthLib.NonprimeSeedSource
import TruthLib.NonprimeHullTransfer
import TruthLib.NonprimeHullProfile
import TruthLib.NonprimeCriterion

/-! The model-theoretic part of the paper's nonprime corollary, with no
unproved input about the existence of a suitable model. -/
namespace TruthLib.Nonprime
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Tarski.Structure
open TruthLib.DefinableElements
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

theorem exists_nonprime_with_cofinal_definables :
    ∃ (M : Type) (_ : ORingStructure M) (_ : M↓[ℒₒᵣ] ⊧* 𝗣𝗔),
      (∃ (K : Type) (_ : ORingStructure K), (M ≡ₑ[ℒₒᵣ] K) ∧
        IsEmpty (M ≼ₑ[ℒₒᵣ] K)) ∧
      ∀ x : M, ∃ y ∈ definableElements ℒₒᵣ M, x < y := by
  obtain ⟨K, N, _, _, _, _, e, a, b, hK, ha, hn⟩ :=
    TruthLib.NonprimeExistence.exists_pointwise_proper_below
  let I := imageHull e.emb
  let hH := cofinalHullElementary e
  let _ : I.carrier↓[ℒₒᵣ] ⊧* 𝗣𝗔 := IsElementary.modelsTheory hH.isElementary
  obtain ⟨hc, z, hz⟩ := hull_cofinal_and_proper e hK hH.isElementary ha
    (fun k h => hn k h.symm)
  exact ⟨I.carrier, inferInstance, inferInstance, nonprime_witness hz, hc⟩

end TruthLib.Nonprime
