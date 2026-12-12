import PropSnd.NumeralRule.NativeExpandedMain
import PropSnd.NumeralRule.NativeSigmaWitness

/-! Paper IV, Theorem 1. A closed standard program uses the Gödel
sentence of the expanded presentation instead of the manuscript's
A_ω contradiction checker. No semantic, consistency, or compiler
assumption is supplied to the main theorem. -/
namespace PropSnd.NumeralRule.NativeExpanded
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PositiveHistory
open scoped LO.FirstOrder.Arithmetic
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
attribute [local instance] languageCode languageDef baseDelta

/-- Search certificates for the exact lifted Gödel sentence. -/
def marker : Program := NativeSigmaWitness.test detector targetNat

theorem marker_primrec : Primrec (Native.run marker) := Native.run_primrec _

theorem marker_detects : Detects marker :=
  fun _ _ _ => NativeSigmaWitness.test_exact detector targetNat

theorem marker_pa :
    𝗣𝗔 ⊢ (“(∃ b, !marker.graph.val 1 b) ↔ !detector.val ↑targetNat” : Sentence ℒₒᵣ) :=
  NativeSigmaWitness.test_pa detector targetNat

theorem marker_exact {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :
    (∃ b : V, marker.eval b = 1) ↔ ∃ d : V, base.Proof d (⌜lift G⌝ : V) :=
  marker_detects.exact_proof

theorem marker_std (n : ℕ) : (marker.eval n : ℕ) ≠ 1 := marker_detects.std n

theorem marker_noHit_unprovable : ¬ rigidityTheory ⊢ cutoffNoHit marker :=
  marker_detects.not_proves_noHit

def rho : Program := rhoActual marker descentMajorant

theorem rho_spec : MainSpec rho := marker_detects.main

/-- All clauses in one closed existential statement. -/
theorem idempotent_counterexample : ∃ ρ : Program, MainSpec ρ := ⟨rho,rho_spec⟩

end
end PropSnd.NumeralRule.NativeExpanded
