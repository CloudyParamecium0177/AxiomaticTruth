import TruthLib.SlotDictionarySourcesCheck

namespace TruthLib.RigidityFullReflection.SlotDictionary
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ATPortableBounded ATPortableBounded.DirectRow ATPortableBounded.SlotDictionary
open RigidityCompactStages.slotLiteralFinal
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

attribute [local irreducible] RigidityCompactStages.slotLiteralFinal.stageCut actualSources shell Sources.leaves

/-- Pointwise semantic readout shared with the 4.24 program, including
all actual row bounds. The fixed data are plugged in below. -/
def dictionaryHit (s : Sources) (x : V) : Prop :=
  let d := π₁ x
  let S := π₁ (π₂ x)
  let B := π₂ (π₂ x)
  d ∈ S ∧ fstIdx d < B ∧ fstIdx d = {13} ∧
    ∀ i ∈ S, ∃ K < B, (shell s.leaves).holds ![K,i,S]

theorem dictionaryHit_exact (x : V) :
    dictionaryHit actualSources x ↔ V ⊧/![x] RigidityCompactStages.slotLiteralFinal.stageCut.val := by
  have e : ⟪π₁ x,⟪π₁ (π₂ x),π₂ (π₂ x)⟫⟫ = x := by rw [pair_unpair,pair_unpair]
  exact (actual_stageCut_packed (π₁ x) (π₁ (π₂ x)) (π₂ (π₂ x))).symm.trans
    (Iff.of_eq (congrArg (fun k => V ⊧/![k] RigidityCompactStages.slotLiteralFinal.stageCut.val) e))

#print axioms dictionaryHit_exact

theorem dictionaryHit_least (n j : V) :
    (j ≤ n ∧ dictionaryHit actualSources j ∧ ∀ i < j, ¬ dictionaryHit actualSources i) ↔
    (j ≤ n ∧ (V ⊧/![j] RigidityCompactStages.slotLiteralFinal.stageCut.val) ∧ ∀ i < j, ¬(V ⊧/![i] RigidityCompactStages.slotLiteralFinal.stageCut.val)) := by
  simp only [dictionaryHit_exact]

#print axioms dictionaryHit_least

theorem dictionaryHit_noStandard (k : Nat) :
    ¬ dictionaryHit actualSources (k : V) :=
  fun h => RigidityCompactStages.slotLiteralFinal.stageCut_no_standard_hit k ((dictionaryHit_exact _).mp h)

#print axioms dictionaryHit_noStandard

theorem dictionaryHit_some :
    (∃ j : V, dictionaryHit actualSources j) ↔ Provable RigidityCompactStages.slotLiteralFinal.theory (⌜(⊥ : ArithmeticSentence)⌝ : V) := by
  simp only [dictionaryHit_exact,RigidityCompactStages.slotLiteralFinal.stageCut_some_iff]

#print axioms dictionaryHit_some

theorem dictionaryHit_exists_least (h : Provable RigidityCompactStages.slotLiteralFinal.theory (⌜(⊥ : ArithmeticSentence)⌝ : V)) :
    ∃ j : V, dictionaryHit actualSources j ∧ ∀ i < j, ¬ dictionaryHit actualSources i := by
  simpa only [dictionaryHit_exact] using RigidityCompactStages.slotLiteralFinal.stageCut_exists_least h

#print axioms dictionaryHit_exists_least

theorem stageCutCon_iff_no_dictionaryHit :
    (V↓[ℒₒᵣ] ⊧ RigidityCompactStages.slotLiteralFinal.stageCutCon) ↔ ¬ ∃ x : V, dictionaryHit actualSources x := by
  simp [dictionaryHit_exact,RigidityCompactStages.slotLiteralFinal.stageCutCon,models_iff,Semiformula.Evalb]

#print axioms stageCutCon_iff_no_dictionaryHit

theorem omega_not_prove_no_dictionaryHit : omega ⊬ RigidityCompactStages.slotLiteralFinal.stageCutCon :=
  RigidityCompactStages.slotLiteralFinal.omega_not_prove_stageCutCon

#print axioms omega_not_prove_no_dictionaryHit

end TruthLib.RigidityFullReflection.SlotDictionary
