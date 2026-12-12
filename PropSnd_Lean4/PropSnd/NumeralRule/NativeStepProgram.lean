import PropSnd.NumeralRule.NamedFormulaProgram
import PropSnd.NumeralRule.WitnessVectorBase

namespace PropSnd.NumeralRule.NativeStepProgram
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Definability
open NamedEncode WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Input is the actual packed triple ⟪i,K,w⟫. The outer rank tests
the numeral for the *old named sentence code*, not its native image. -/
def stepNamedProgram (base : Semisentence ℒₒᵣ 2) : Program :=
  let omega := Program.neg (Internal.atProgram base)
  .imp omega (.call (Internal.atProgram base)
    (.pair (.plus (.fst .arg) .one) (.pair (.fst (.snd .arg)) omega)))

def stepTargetProgram (base : Semisentence ℒₒᵣ 2) : Program :=
  .call encodeFormulaP (stepNamedProgram base)

theorem stepTargetProgram_primrec (base : Semisentence ℒₒᵣ 2) :
    Primrec (Native.run (stepTargetProgram base)) := Native.run_primrec _

theorem stepNamedProgram_exact (base : Semisentence ℒₒᵣ 2) (i K w : V) :
    (stepNamedProgram base).eval ⟪i,K,w⟫ =
      imp (Code.neg (Internal.atCode base i K w))
        (Internal.atCode base (i+1) K (Code.neg (Internal.atCode base i K w))) := by
  simp [stepNamedProgram,Internal.atCode]

theorem stepTargetProgram_exact (base : Semisentence ℒₒᵣ 2) (i K w : V) :
    (stepTargetProgram base).eval ⟪i,K,w⟫ =
      encodeFormula (imp (Code.neg (Internal.atCode base i K w))
        (Internal.atCode base (i+1) K (Code.neg (Internal.atCode base i K w)))) := by
  simp [stepTargetProgram,encodeFormulaP_exact,stepNamedProgram_exact]

theorem stepTargetProgram_formula (base : Semisentence ℒₒᵣ 2) (i K w : V) :
    IsFormula ℒₒᵣ ((stepTargetProgram base).eval ⟪i,K,w⟫) := by
  rw [stepTargetProgram_exact]
  exact (encode_signed _).1

attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne

/-- Actual arithmetic verifier specification, distinct from a truth
reflection statement. The generator is external standard syntax. -/
def stepVerification (base : Semisentence ℒₒᵣ 2) (gen : Program) : Sentence ℒₒᵣ :=
  “∀ i K w, !sentenceDef w →
    ∃ t u d f, !pairDef u K w ∧ !pairDef t i u ∧
      !gen.graph d t ∧ !(stepTargetProgram base).graph f t ∧
      !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne in
theorem models_stepVerification (base : Semisentence ℒₒᵣ 2) (gen : Program) :
    Models V (stepVerification base gen) ↔
      ∀ i K w : V, Sent w →
        (𝗣𝗔 : ArithmeticTheory).Proof (gen.eval ⟪i,K,w⟫)
         ((stepTargetProgram base).eval ⟪i,K,w⟫) := by
  simp [stepVerification,models_iff,(Program.impl _).spec.iff]

/-- Once a checker-correct standard PR compiler has been given in every
PA model, its arithmetic universal specification is PA-provable. -/
theorem paVerifiesStep_of_checker (base : Semisentence ℒₒᵣ 2) (gen : Program)
    (h : ∀ (M : Type) [ORingStructure M] [M ⊧ₘ* 𝗣𝗔], ∀ i K w : M, Sent w →
      (𝗣𝗔 : ArithmeticTheory).Proof (gen.eval ⟪i,K,w⟫)
        ((stepTargetProgram base).eval ⟪i,K,w⟫)) :
    (𝗣𝗔 : ArithmeticTheory) ⊢ stepVerification base gen := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  exact (models_stepVerification base gen).mpr (h M)

end
end PropSnd.NumeralRule.NativeStepProgram
