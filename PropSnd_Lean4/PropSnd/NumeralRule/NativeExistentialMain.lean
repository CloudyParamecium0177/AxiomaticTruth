import PropSnd.NumeralRule.NativeExistentialConjugate

/-! Paper IV, Theorem 1 in its literal primitive-∃ language. This uses
the expanded-theory Gödel marker, not the manuscript's A_ω marker. -/
namespace PropSnd.NumeralRule.NativeExistential
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Witness Code PositiveHistory PropSnd.Rigidity
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

/-- The source, the target, and the separating sentence are shared by
both choices concerning the optional typing axiom. -/
theorem countable_switch :
    ∃ (V : Type) (_ : ORingStructure V) (_ : V ⊧ₘ* 𝗣𝗔) (_ : Countable V) (U : V → Prop),
      let S := fun s => U (rho.eval s)
      (∀ typed : Bool, (expanded U).toStruc ⊧* theory typed ∧
        (expanded S).toStruc ⊧* theory typed) ∧
      Simul.Reg U ∧ Simul.Reg S ∧
      ∃ e : V, Sent e ∧ (∀ n : ℕ, (n:V) < e) ∧ U e ∧ ¬ S e :=
  SingleTest.countable_switch NativeExpanded.marker NativeExpanded.marker_std
    NativeExpanded.marker_noHit_unprovable

theorem not_rigid (typed : Bool) : ¬ theory typed ⊢ rigiditySentence rho :=
  SingleTest.not_rigid (ρ:=rho) countable_switch typed

/-- A single parameter-free program, fixed before all model choices.
The compositional and rigidity assertions are object-language statements. -/
theorem idempotent_counterexample :
    ∃ ρ : Program, Primrec (Native.run ρ) ∧ Primrec (fun n : ℕ => ρ.eval n) ∧
      ProvablyFunctional ρ.graph.val ∧
      (∀ n : ℕ, Native.run ρ n = n) ∧
      (∀ (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ), ρ.eval (n:V) = (n:V)) ∧
      (∀ (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (s : V), ¬Sent s → ρ.eval s = s) ∧
      (𝗣𝗔 ⊢ preservesSentenceCodes ρ) ∧
      (𝗣𝗔 ⊢ Tags.idempotenceSentence ρ) ∧
      (𝗣𝗔 ⊢ NativeExpanded.fixesOffSentence ρ) ∧
      (∀ typed : Bool, (theory typed ⊢ compPreimage ρ) ∧
        (¬ theory typed ⊢ rigiditySentence ρ) ∧
        (∀ σ : Sentence L, theory typed ⊢ σ → theory typed ⊢ substT (preimageTruth ρ) σ) ∧
        ∀ (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (U : V → Prop),
          (expanded U).toStruc ⊧* theory typed →
          (expanded fun s => U (ρ.eval s)).toStruc ⊧* theory typed) ∧
      (∃ (V : Type) (_ : ORingStructure V) (_ : V ⊧ₘ* 𝗣𝗔) (_ : Countable V) (U : V → Prop),
        let S := fun s => U (ρ.eval s)
        (∀ typed : Bool, (expanded U).toStruc ⊧* theory typed ∧
          (expanded S).toStruc ⊧* theory typed) ∧
        Simul.Reg U ∧ Simul.Reg S ∧
        ∃ e : V, Sent e ∧ (∀ n : ℕ, (n:V) < e) ∧ U e ∧ ¬ S e) :=
  ⟨rho,SingleTest.of_switch NativeExpanded.marker NativeExpanded.marker_std countable_switch⟩

end
end PropSnd.NumeralRule.NativeExistential
