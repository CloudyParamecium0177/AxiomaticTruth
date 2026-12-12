import TruthLib.RigidityArithmeticUpperCutTableBinary
import TruthLib.PAAxiomValidity
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open SatBlock
set_option linter.style.haveILetI false
open TruthLib.RigidityFullReflection
set_option maxHeartbeats 800000

theorem fullNext_sentential (T : ArithmeticTheory) [T.Δ₁]
    (hT : ∀ p ∈ T.Δ₁Class (V := M), (ℒₒᵣ).IsSentence p) :
    ∀ p ∈ (fullNext T).Δ₁Class (V := M), (ℒₒᵣ).IsSentence p := by
  intro p hp
  rcases (fullNextClass_exact T _).mp hp with h|h
  · exact hT _ h
  obtain ⟨k,_,b,_,q,_,hq,_,rfl⟩ := h
  have hB := nativeReflectionMatrix_typed T hq
  rw [uniformReflectionCode,←qqAlls_succ']
  change (ℒₒᵣ).IsSentence (qqAlls (nativeReflectionMatrix T k q) (k+1))
  apply Language.IsSemisentence.of_shift_eq
  · exact IsSemiformula.qqAlls (by simpa using hB.isSemiformula)
  · rw [shift_qqAlls hB.isSemiformula.isUFormula,hB.shift_eq]

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem compactStage_succ_class (n : ℕ) (p : M) :
    p ∈ (compactStage (n+1)).Δ₁Class ↔ p ∈ (fullNext (compactStage n)).Δ₁Class := by
  cases e : compactStageData n
  simp [compactStage,compactStageData]
  rfl

theorem compactStage_includes_PA (n : ℕ) :
    ∀ p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class (V := M), p ∈ (compactStage n).Δ₁Class := by
  induction n with
  | zero => exact fun p hp => (compactPA_class p).mpr hp
  | succ n ih =>
    intro p hp
    exact (compactStage_succ_class n p).mpr ((fullNextClass_exact (compactStage n) p).mpr (Or.inl (ih p hp)))

theorem compactStage_sentential (n : ℕ) :
    ∀ p ∈ (compactStage n).Δ₁Class (V := M), (ℒₒᵣ).IsSentence p := by
  induction n with
  | zero =>
    intro p hp
    exact TruthLib.PAAxiomValidity.pa_axiom_sentence ((compactPA_class p).mp hp)
  | succ n ih =>
    intro p hp
    exact fullNext_sentential (compactStage n) ih p ((compactStage_succ_class n p).mp hp)

end TruthLib.RigidityArithmeticUpper.CutLanguage
