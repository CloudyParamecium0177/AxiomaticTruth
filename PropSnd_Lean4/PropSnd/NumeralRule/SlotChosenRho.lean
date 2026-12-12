import PropSnd.NumeralRule.SlotChosenProgram
import PropSnd.NumeralRule.PositiveHistoryObjectCutoffGate

namespace PropSnd.NumeralRule.SlotDirectCutoff
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Witness PropSnd.NumeralRule.PositiveHistory
open ATPortableBounded.SlotDictionary.Frozen.Data
open scoped LO.FirstOrder.Arithmetic
attribute [local irreducible] chosen chosenTest dictionaryHit

/-- The very arithmetic sentence lifted to the truth-language cutoff gate. -/
def chosenNoHit : Sentence ℒₒᵣ := “∀ j, ¬!chosenTest.graph 1 j”

theorem chosenNoHit_lift : lift chosenNoHit = cutoffNoHit chosenTest := rfl

theorem chosenNoHit_iff {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :
    V ⊧ₘ chosenNoHit ↔ ∀ j : V, ¬ dictionaryHit chosen j := by
  simp only [chosenNoHit,models_iff]
  simp [(Program.impl (V:=V) chosenTest).spec.iff]
  change (∀ x : V, ¬ (1:V) = chosenTest.eval x) ↔ _
  exact forall_congr' (fun j => not_congr (eq_comm.trans (chosenTest_exact j)))

theorem chosenNoHit_pa : PAL ⊢ (cutoffNoHit chosenTest ⭤ lift chosenNoHit) := by
  apply proveInPA (Set.Subset.rfl)
  intro W _ _ T _
  rw [chosenNoHit_lift]
  simp

/-- Fixed arithmetic program used throughout the remaining conclusions. -/
noncomputable def chosenRho : Program := rhoActual chosenTest descentMajorant

theorem chosenRho_primrec : Primrec (Native.run chosenRho) :=
  rhoActual_primrec chosenTest descentMajorant

theorem chosenRho_paIdempotent : 𝗣𝗔 ⊢ Tags.idempotenceSentence chosenRho :=
  rhoActual_paIdempotent chosenTest descentMajorant

theorem chosenRho_paPreservesSentenceCodes : 𝗣𝗔 ⊢ preservesSentenceCodes chosenRho :=
  rhoBox_paPreservesSentenceCodes chosenTest

theorem chosenRho_proves_compositional : rigidityTheory ⊢ compositionalPreimage chosenRho :=
  rhoBox_proves_compositional chosenTest

theorem chosenRho_preserves_CT0REG
    {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {U : V → Prop}
    (ct : (expanded U).toStruc ⊧* CT0) (reg : Simul.Reg U) :
    let S := fun s => U (chosenRho.eval s)
    (expanded S).toStruc ⊧* CT0 ∧ Simul.Reg S :=
  rhoBox_preserves_CT0REG ct reg chosenTest

theorem chosenTest_std_of_noHit (std : ∀ j : ℕ, ¬ dictionaryHit chosen j) :
    ∀ j : ℕ, chosenTest.eval j ≠ 1 :=
  fun j hj => std j ((chosenTest_exact j).mp hj)

theorem chosenRho_fixed_of_noHit {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
    (std : ∀ j : ℕ, ¬ dictionaryHit chosen j) (s : ℕ) :
    chosenRho.eval (s : V) = (s : V) :=
  rhoBox_fixed_standard_of_nat_no_hit chosenTest (chosenTest_std_of_noHit std) s

theorem chosenRho_not_proves_rigidity_of_noHit
    (std : ∀ j : ℕ, ¬ dictionaryHit chosen j)
    (hn : ¬ rigidityTheory ⊢ lift chosenNoHit) :
    ¬ rigidityTheory ⊢ rigiditySentence chosenRho :=
  rhoBox_not_proves_rigidity_of_test chosenTest (chosenTest_std_of_noHit std) hn

theorem chosenRho_counterexample_of_noHit
    (std : ∀ j : ℕ, ¬ dictionaryHit chosen j)
    (hn : ¬ rigidityTheory ⊢ lift chosenNoHit) :
    ∃ (V : Type) (_ : ORingStructure V) (_ : V ⊧ₘ* 𝗣𝗔) (_ : Countable V) (U : V → Prop),
      (expanded U).toStruc ⊧* CT0 ∧ Simul.Reg U ∧
      let S := fun s => U (chosenRho.eval s)
      (expanded S).toStruc ⊧* CT0 ∧ Simul.Reg S ∧
        ∃ e : V, Code.Sent e ∧ U e ∧ ¬ S e :=
  rhoBox_counterexample_of_single_test chosenTest (chosenTest_std_of_noHit std) hn

#print axioms chosenNoHit_lift
#print axioms chosenNoHit_iff
#print axioms chosenNoHit_pa
#print axioms chosenRho_primrec
#print axioms chosenRho_paIdempotent
#print axioms chosenRho_paPreservesSentenceCodes
#print axioms chosenRho_proves_compositional
#print axioms chosenRho_preserves_CT0REG
#print axioms chosenTest_std_of_noHit
#print axioms chosenRho_fixed_of_noHit
#print axioms chosenRho_not_proves_rigidity_of_noHit
#print axioms chosenRho_counterexample_of_noHit
end PropSnd.NumeralRule.SlotDirectCutoff
