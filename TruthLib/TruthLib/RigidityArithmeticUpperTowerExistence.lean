import TruthLib.RigidityArithmeticUpperTowerModel
import TruthLib.RigidityArithmeticUpperTowerMarker
import TruthLib.RigidityArithmeticUpperCutTableSeedNode

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 750000

open TruthLib.RigidityFullReflection (omega PA_subset_omega)
open TruthLib.RigidityFullReflection.RigidityCompactStages.slotLiteralFinal
attribute [local irreducible] proofMatrix stageCut
open CutLanguage
set_option maxHeartbeats 2200000
set_option maxRecDepth 2200

/-- Arithmetic upper bound, in the form of a countable witness for the
entire arithmetic theory. Neither an expansion on the initial domain
nor elementary embeddings in the truth language are assumed. -/
theorem countable_equivalent {M : Type} [ORingStructure M] (hΩ : M↓[ℒₒᵣ] ⊧* omega) :
    ∃ A : CountableCT, ∀ φ : ArithmeticSentence,
      (A.carrier↓[ℒₒᵣ] ⊧ φ ↔ M↓[ℒₒᵣ] ⊧ φ) := by
  let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_theory_iff.mpr fun φ hφ =>
    (models_theory_iff.mp hΩ) φ (PA_subset_omega hφ)
  exact model_of_seed (seed_node_theory hΩ)

theorem arithmetic_upper {φ : ArithmeticSentence}
    (h : ∀ A : CountableCT, A.carrier↓[ℒₒᵣ] ⊧ φ) : omega ⊢ φ := by
  let : 𝗣𝗔 ⪯ omega := WeakerThan.ofSubset PA_subset_omega
  let : 𝗘𝗤 ℒₒᵣ ⪯ omega := WeakerThan.trans (𝓣 := 𝗣𝗔) inferInstance inferInstance
  apply complete omega
  intro M _ hM
  obtain ⟨A,hA⟩ := countable_equivalent hM
  exact (hA φ).mp (h A)

/-- Existence, without a seed or a model assumption. The same slot proof
checker supplies both the consistency sentence and the least cutoff. -/
theorem countable_marked :
    ∃ A : CountableCT, A.carrier↓[ℒₒᵣ] ⊧* omega ∧
      A.carrier↓[ℒₒᵣ] ⊧ (∼stageCutCon : ArithmeticSentence) ∧
      Provable TruthLib.RigidityFullReflection.RigidityCompactStages.slotLiteralFinal.theory (⌜(⊥ : ArithmeticSentence)⌝ : A.carrier) ∧
      ∃ b : A.carrier, FirstHit b ∧ ∀ n : ℕ, (n : A.carrier) < b := by
  obtain ⟨M,hAr,hΩ,hφ⟩ := arithmetic_marker
  obtain ⟨A,hA⟩ := countable_equivalent hΩ
  have hΩ' : A.carrier↓[ℒₒᵣ] ⊧* omega := models_theory_iff.mpr fun φ h =>
    (hA φ).mpr ((models_theory_iff.mp hΩ) φ h)
  have hφ' := (hA _).mpr hφ
  obtain ⟨b,hb⟩ := firstHit_of_marker hφ'
  exact ⟨A,hΩ',hφ',stageCut_some_iff.mp ⟨b,hb.1⟩,b,hb,hb.large⟩

/-- The unbundled existence statement displays every truth assumption,
including global reflection for the actual internal PA proof relation. -/
theorem countable_ct0_slot :
    ∃ (M : Type) (_ : ORingStructure M) (_ : M↓[ℒₒᵣ] ⊧* 𝗣𝗔) (_ : Countable M)
        (T : M → Prop) (b : M),
      NativeCT0 T ∧ LocallyCoded T ∧
      (∀ p : M, (ℒₒᵣ).IsSentence p → Provable 𝗣𝗔 p → T p) ∧
      M↓[ℒₒᵣ] ⊧* omega ∧ M↓[ℒₒᵣ] ⊧ (∼stageCutCon : ArithmeticSentence) ∧
      Provable TruthLib.RigidityFullReflection.RigidityCompactStages.slotLiteralFinal.theory (⌜(⊥ : ArithmeticSentence)⌝ : M) ∧
      FirstHit b ∧ (∀ n : ℕ, (n : M) < b) ∧
      portableStageCut.holds ![b] ∧ ∀ y < b, ¬portableStageCut.holds ![y] := by
  obtain ⟨A,hΩ,hφ,hpr,b,hb,hlarge⟩ := countable_marked
  exact ⟨A.carrier,A.arith,A.pa,A.small,A.T,b,A.ct,A.coded,fun _ => A.reflects,
    hΩ,hφ,hpr,hb,hlarge,hb.portable⟩

end TruthLib.RigidityArithmeticUpper.Tower
