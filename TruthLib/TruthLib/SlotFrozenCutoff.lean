import TruthLib.SlotFrozenCheckInd
import TruthLib.SlotFrozenCheckContext
import TruthLib.SlotFrozenCheckRecipes
import TruthLib.SlotDictionaryCutoff

namespace TruthLib.RigidityFullReflection.Frozen
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ATPortableBounded ATPortableBounded.DirectRow ATPortableBounded.SlotDictionary
open ATPortableBounded.SlotDictionary.Frozen ATPortableBounded.SlotDictionary.Frozen.Data
open RigidityCompactStages RigidityFullReflection.SlotDictionary

attribute [local irreducible] compactPA sigmaContext piContext nthDef numeralGraph lenDef
  provM substsGraphRecipe nativePAMinusList
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Literal identity of all ten constituent syntax trees. -/
theorem fixed_eq_target : fixed = target := by
  simp only [target, fixed, checkedMinus, checkedStartS, checkedStartP,
    checkedTemplateS, checkedTemplateP, checkedNth, checkedNumeral, checkedLen,
    checkedProv, checkedSub]

attribute [local irreducible] fixed target actualSources Roots.sources

/-- In particular the six sources used by the old program are the exact
ones selected by the modern checker, including the fourth quotation. -/
theorem chosen_exact : chosen = actualSources :=
  (congrArg Roots.sources fixed_eq_target).trans target_exact

#print axioms fixed_eq_target
#print axioms chosen_exact

attribute [local irreducible] chosen dictionaryHit shell Sources.leaves slotLiteralFinal.stageCut
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem chosenHit_exact (x : V) :
    dictionaryHit chosen x ↔ V ⊧/![x] slotLiteralFinal.stageCut.val := by
  rw [chosen_exact,dictionaryHit_exact]

theorem chosenHit_packed (d S B : V) :
    (V ⊧/![⟪d,⟪S,B⟫⟫] slotLiteralFinal.stageCut.val) ↔
      d ∈ S ∧ fstIdx d < B ∧ fstIdx d = {13} ∧
        ∀ i ∈ S, ∃ K < B, (shell chosen.leaves).holds ![K,i,S] := by
  rw [chosen_exact]
  exact actual_stageCut_packed d S B

theorem chosenHit_least (n j : V) :
    (j ≤ n ∧ dictionaryHit chosen j ∧ ∀ i < j, ¬ dictionaryHit chosen i) ↔
    (j ≤ n ∧ (V ⊧/![j] slotLiteralFinal.stageCut.val) ∧ ∀ i < j, ¬(V ⊧/![i] slotLiteralFinal.stageCut.val)) := by
  rw [chosen_exact]
  exact dictionaryHit_least n j

theorem chosenHit_noStandard (k : Nat) :
    ¬ dictionaryHit chosen (k : V) := by
  rw [chosen_exact]
  exact dictionaryHit_noStandard k

theorem chosenHit_nat (k : Nat) : ¬ dictionaryHit chosen k :=
  fun h => chosenHit_noStandard (V:=ℕ) k (by simpa using h)

theorem chosenHit_some :
    (∃ j : V, dictionaryHit chosen j) ↔ Provable slotLiteralFinal.theory (⌜(⊥ : ArithmeticSentence)⌝ : V) := by
  rw [chosen_exact]
  exact dictionaryHit_some

theorem chosenHit_exists_least (h : Provable slotLiteralFinal.theory (⌜(⊥ : ArithmeticSentence)⌝ : V)) :
    ∃ j : V, dictionaryHit chosen j ∧ ∀ i < j, ¬ dictionaryHit chosen i := by
  rw [chosen_exact]
  exact dictionaryHit_exists_least h

theorem stageCutCon_iff_no_chosenHit :
    (V↓[ℒₒᵣ] ⊧ slotLiteralFinal.stageCutCon) ↔ ¬ ∃ x : V, dictionaryHit chosen x := by
  rw [chosen_exact]
  exact stageCutCon_iff_no_dictionaryHit

theorem omega_not_prove_no_chosenHit : omega ⊬ slotLiteralFinal.stageCutCon :=
  slotLiteralFinal.omega_not_prove_stageCutCon

#print axioms chosenHit_exact
#print axioms chosenHit_packed
#print axioms chosenHit_least
#print axioms chosenHit_noStandard
#print axioms chosenHit_nat
#print axioms chosenHit_some
#print axioms chosenHit_exists_least
#print axioms stageCutCon_iff_no_chosenHit
#print axioms omega_not_prove_no_chosenHit

end TruthLib.RigidityFullReflection.Frozen
