import TruthLib.RigidityArithmeticUpperCutTableFirst
import TruthLib.RigidityArithmeticUpperCutTableOracleConsistency
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open SatBlock
set_option linter.style.haveILetI false
open TruthLib.RigidityFullReflection
open InternalPrefix.Merge.Normalize
set_option maxHeartbeats 900000
set_option maxRecDepth 1300

variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hd : ArithmeticDiagramAccepted (M := M) oracle)

include ι hι ind hd in
theorem compactStage_mixed_from_arithmetic
    (n : ℕ) (hA : ∀ p : M, oracle.Evalb ![p] → (ℒₒᵣ).IsSentence p)
    (h0 : RelativeConsistent (compactStage (n+1)) (fun p : M => oracle.Evalb ![p])) :
    RelativeConsistent (cutBase (compactStage n))
      (fun p : M => (secondOracle ι oracle (compactStage n)).Evalb ![p]) := by
  apply compactStage_secondOracle ι hι ind oracle (fun p hp => old_sentence (hA p hp)) hd n
  apply first_cutbase_consistent (fullNext (compactStage n)) _ ι hι ind oracle
    (fullNext_sentential _ (compactStage_sentential n)) hA
  · cases e : compactStageData n
    simp [compactStage,compactStageData] at h0 ⊢
    exact h0
  · intro p hp
    exact (fullNextClass_exact (compactStage n) p).mpr (Or.inl (compactStage_includes_PA n p hp))

include ι hι ind hd in
theorem compactStage_mixed_from_GR
    (n : ℕ) (a : M) (S : M → M → Prop)
    (hA : ∀ p : M, oracle.Evalb ![p] ↔ oldDiagram (L:=ℒₒᵣ) (SigmaPullback a 0) S p)
    (hf : ¬ S (^⊥ : M) 0)
    (GR : ∀ p : M, (ℒₒᵣ).IsSentence p → SigmaPullback a 0 p →
      RelativeProvable (compactStage (n+1)) (oldDiagram (L:=ℒₒᵣ) (SigmaPullback a 0) S) p → S p 0) :
    RelativeConsistent (cutBase (compactStage n))
      (fun p : M => (secondOracle ι oracle (compactStage n)).Evalb ![p]) := by
  apply compactStage_mixed_from_arithmetic ι hι ind oracle hd n (fun p h => ((hA p).mp h).1)
  have he : (fun p : M => oracle.Evalb ![p]) = oldDiagram (L:=ℒₒᵣ) (SigmaPullback a 0) S :=
    funext fun p => propext (hA p)
  rw [he]
  exact oldDiagram_consistent_of_GR (compactStage (n+1)) _ S
    (sigmaPullback_bounded (by simp) (by simp)) hf GR

end TruthLib.RigidityArithmeticUpper.CutLanguage
