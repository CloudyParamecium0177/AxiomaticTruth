import TruthLib.RigidityCompactReflectionStages

namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 700000
attribute [local irreducible] compactPA compactPAMinus compactQuoteList

noncomputable def compactStageCodes (n : ℕ) : ℕ × ℕ := axiomCodes (compactStage n)

theorem compactNext_exact (T : ArithmeticTheory) [T.Δ₁] :
    stageCore (axiomCodes T) = axiomCodes (fullNext T) := by
  have hp : provRaw (axiomCodes T) = Encodable.encode T.standardProvability.prov := by
    rw [axiomCodes,provRaw_quote,Sentence.quote_eq_encode_nat]
  unfold stageCore nextAxiomCodes
  rw [hp,reflectionSigmaRaw_quote,reflectionPiRaw_quote]
  rfl

theorem compactStageCore_quote (n : ℕ) : stageCore (compactStageCodes n) = compactStageCodes (n+1) := by
  have h := compactNext_exact (compactStage n)
  unfold compactStageCodes at *
  calc
    _ = axiomCodes (fullNext (compactStage n)) := h
    _ = _ := by cases e : compactStageData n; rfl

end TruthLib.RigidityFullReflection
