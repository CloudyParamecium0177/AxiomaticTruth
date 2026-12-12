import AlphaCentauri.Model.DefinableElements
import TruthLib.NonprimeExtension

namespace TruthLib.NonprimeExistence
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

theorem dcl_source_pointwise (N : Type) [ORingStructure N] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (x : definableElements ℒₒᵣ N) :
    x ∈ definableElements ℒₒᵣ (definableElements ℒₒᵣ N) := by
  obtain ⟨φ, hφ⟩ := mem_definableElements_iff.mp x.2
  apply mem_definableElements_iff.mpr
  refine ⟨φ, fun y => ?_⟩
  have he := definableClosure.isElementary (∅ : Set N)
    (φ := Rewriting.emb φ) trivial ![y] fun _ => x
  have he' : N ⊧/![y.val] φ ↔ (definableElements ℒₒᵣ N) ⊧/![y] φ := by
    simpa [Semiformula.eval_emb, Matrix.comp_vecCons'', Matrix.empty_eq] using he
  exact he'.symm.trans ((hφ y.val).trans Subtype.ext_iff.symm)

/-- There is a pointwise definable PA model with a nonstandard element.
The source is the definable closure in AlphaCentauri's seed model; we use
its already formalized elementary-substructure and G2 construction. -/
theorem exists_nonstandard_pointwise_model :
    ∃ (K : Type) (_ : ORingStructure K) (_ : K↓[ℒₒᵣ] ⊧* 𝗣𝗔),
      (∀ x : K, x ∈ definableElements ℒₒᵣ K) ∧ ∃ b : K, ∀ n : ℕ, (n : K) < b := by
  obtain ⟨N, _, _, b, hdef⟩ := exists_model_nonstandard_sigmaDefinableElement
  let K := definableElements ℒₒᵣ N
  let : K↓[ℒₒᵣ] ⊧* 𝗣𝗔 := definableClosure.models_PA (∅ : Set N)
  obtain ⟨δ, hδ⟩ := mem_sigmaDefinableElements_iff.mp hdef
  have hb : (b : N) ∈ definableElements ℒₒᵣ N := mem_definableElements_iff.mpr ⟨δ.val, hδ⟩
  refine ⟨K, inferInstance, inferInstance, dcl_source_pointwise N, ⟨b, hb⟩, ?_⟩
  intro n
  have casts (m : ℕ) : ((m : K) : N) = (m : N) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [Nat.cast_succ]
      change ((m : K) : N) + 1 = (m : N) + 1
      rw [ih]
  change ((n : K) : N) < (b : N)
  rw [casts]
  exact b.2 n

/-- The actual configuration needed for the cofinal hull construction. -/
theorem exists_pointwise_proper_below :
    ∃ (K N : Type) (_ : ORingStructure K) (_ : ORingStructure N)
      (_ : K↓[ℒₒᵣ] ⊧* 𝗣𝗔) (_ : N↓[ℒₒᵣ] ⊧* 𝗣𝗔),
      ∃ (e : K ≼ₑ[ℒₒᵣ] N) (a : N) (b : K),
        (∀ x : K, x ∈ definableElements ℒₒᵣ K) ∧ a < e b ∧ ∀ x : K, e x ≠ a := by
  obtain ⟨K, _, _, hK, b, hb⟩ := exists_nonstandard_pointwise_model
  obtain ⟨N, _, e, _, a, hab, ha⟩ := NonprimeExtension.exists_elementary_newBelow K b hb
  exact ⟨K, N, inferInstance, inferInstance, inferInstance, inferInstance, e, a, b, hK, hab, ha⟩

end TruthLib.NonprimeExistence
