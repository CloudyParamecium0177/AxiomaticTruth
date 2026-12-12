import PropSnd.NumeralRule.NativeExpandedDiagonal

/-! Single-program specification of Theorem 1, including universal
preservation of bounded induction, simultaneous REG, and a genuine
positive-to-negative change *on one countable arithmetic structure*. -/
namespace PropSnd.NumeralRule.NativeExpanded
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PositiveHistory
open scoped LO.FirstOrder.Arithmetic
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

def MainSpec (ρ : Program) : Prop :=
  Primrec (Native.run ρ) ∧
  (∀ n : ℕ, (ρ.eval n : ℕ) = n) ∧
  (∀ (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ), ρ.eval (n:V) = (n:V)) ∧
  (∀ (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (s : V), ¬Code.Sent s → ρ.eval s = s) ∧
  (𝗣𝗔 ⊢ preservesSentenceCodes ρ) ∧
  (𝗣𝗔 ⊢ Tags.idempotenceSentence ρ) ∧
  (rigidityTheory ⊢ compositionalPreimage ρ) ∧
  (¬ rigidityTheory ⊢ rigiditySentence ρ) ∧
  (∀ (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (U : V → Prop),
    (expanded U).toStruc ⊧* CT0 → Simul.Reg U →
    let S := fun s => U (ρ.eval s)
    (expanded S).toStruc ⊧* CT0 ∧ Simul.Reg S) ∧
  (∃ (V : Type) (_ : ORingStructure V) (_ : V ⊧ₘ* 𝗣𝗔) (_ : Countable V) (U : V → Prop),
    (expanded U).toStruc ⊧* CT0 ∧ Simul.Reg U ∧
    let S := fun s => U (ρ.eval s)
    (expanded S).toStruc ⊧* CT0 ∧ Simul.Reg S ∧
      ∃ e : V, Code.Sent e ∧ U e ∧ ¬ S e)

theorem Detects.main {test : Program} (h : Detects test) :
    MainSpec (rhoActual test descentMajorant) := by
  exact ⟨rhoActual_primrec test descentMajorant,
    fun _ => BoundedCutoff.retract_of_no_hit _ _ _ (fun j _ => h.std j),
    fun _ _ _ => rhoBox_fixed_standard_of_nat_no_hit test h.std,
    fun _ _ _ => rhoBox_fixes_nonsentence test,
    rhoBox_paPreservesSentenceCodes test,rhoActual_paIdempotent test descentMajorant,
    rhoBox_proves_compositional test,
    rhoBox_not_proves_rigidity_of_test test h.std h.not_proves_noHit,
    fun _ _ _ _ ct rg => rhoBox_preserves_CT0REG ct rg test,
    rhoBox_counterexample_of_single_test test h.std h.not_proves_noHit⟩

end
end PropSnd.NumeralRule.NativeExpanded
