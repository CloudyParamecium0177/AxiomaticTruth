import PropSnd.NumeralRule.FinitePAProof
import PropSnd.Reflection.OldProofTrace

/-! CT₀ verifies internally coded finite extensions of PA on the same
actual proof kernel, provided the added axioms are true. -/
namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Arithmetic PropSnd.Arithmetic.Object
open PropSnd.Reflection.OldKernel
open scoped LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic.Code (zeroEq)
noncomputable section
local instance paDeltaSound : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
set_option maxHeartbeats 1500000
variable {M : Type} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

/-- Literal identification of each accepted node, including a nonstandard
list. This does not turn that list into a fixed external theory. -/
theorem finite_step {k d : M} (hd : Derivation k d) :
    RuleStep (fun p => p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class ∨ Listed k p) (Derivation k) d :=
  (derivation_cases k d).mp hd

theorem readout_progress {R : M → M → Prop} {k : M}
    (laws : RuleReadout R (𝗣𝗔 : ArithmeticTheory))
    (extra : ∀ p, Listed k p → ∀ e, R p e)
    {d : M} (hd : Derivation k d)
    (ih : ∀ j < d, Derivation k j → ∀ e, SeqSat R (fstIdx j) e) :
    ∀ e, SeqSat R (fstIdx d) e :=
  readout_progress_of_step (D := Derivation k)
    (X := fun p => p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class ∨ Listed k p)
    laws.toLogicalReadout (fun p _ h => h.elim (laws.axiomTrue p) (extra p))
    (fun h => finite_step h) hd ih

instance definable_derivation (k : M) : 𝚫₁.Definable (fun v : Fin 1 → M => Derivation k (v 0)) := by
  have h : 𝚫₁.DefinableRel (fun d K : M => Derivation K d) := by
    have hh := (construction (V:=M)).fixpoint_definedΔ₁.to_definable
    apply hh.of_iff
    intro v
    unfold Derivation
    have he : (fun x : Fin 1 => v x.succ) = ![v 1] := by
      funext x
      match x with | ⟨0,_⟩ => rfl
    rw [he]
  exact HierarchySymbol.DefinableRel.comp (f := fun v : Fin 1 → M => v 0)
    (g := fun _ : Fin 1 → M => k) h (by definability) (by definability)

/-- The original finite-extension trace on the same checker. -/
theorem derivation_valid_of_sequent_sentence {T : M → Prop} {R : M → M → Prop}
    (ct : (expanded T).toStruc ⊧* CT0) (top : T zeroEq)
    (k : M) (laws : RuleReadout R (𝗣𝗔 : ArithmeticTheory)) (extra : ∀ p, Listed k p → ∀ e, R p e)
    (G : M → M) [𝚺₁-Function₁ G]
    (gTruth : ∀ s, IsFormulaSet ℒₒᵣ s → (T (G s) ↔ ∀ e, SeqSat R s e))
    {d : M} (hd : Derivation k d) :
    ∀ e, SeqSat R (fstIdx d) e :=
  derivation_readout_of_step (theta_of_CT0 ct) top (D := Derivation k)
    (X := fun p => p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class ∨ Listed k p)
    laws.toLogicalReadout (fun p _ h => h.elim (laws.axiomTrue p) (extra p))
    (fun h => finite_step h) G gTruth hd

theorem provable_readout_of_sequent_sentence {T : M → Prop} {R : M → M → Prop}
    (ct : (expanded T).toStruc ⊧* CT0) (top : T zeroEq)
    (k : M) (laws : RuleReadout R (𝗣𝗔 : ArithmeticTheory)) (extra : ∀ p, Listed k p → ∀ e, R p e)
    (G : M → M) [𝚺₁-Function₁ G]
    (gTruth : ∀ s, IsFormulaSet ℒₒᵣ s → (T (G s) ↔ ∀ e, SeqSat R s e))
    {p : M} (proof : Provable k p) :
    ∀ e, R p e :=
  singleton_readout_of_step (theta_of_CT0 ct) top (D := Derivation k)
    (X := fun p => p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class ∨ Listed k p)
    laws.toLogicalReadout (fun p _ h => h.elim (laws.axiomTrue p) (extra p))
    (fun h => finite_step h) G gTruth proof

end
end PropSnd.NumeralRule.FinitePAProof
