import TruthLib.RigidityArithmeticUpperCutTableActualGR
import TruthLib.RigidityArithmeticUpperCutTableStages
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open SatBlock
set_option linter.style.haveILetI false
open TruthLib.RigidityFullReflection

variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hA : ∀ q : M, oracle.Evalb ![q] → L.IsSentence q)
variable (hd : ArithmeticDiagramAccepted (M := M) oracle)
variable (scope : M → Prop) (S : M → M → Prop)
variable (old : ∀ p, oldDiagram (L := ℒₒᵣ) scope S p → oracle.Evalb ![p])

set_option maxHeartbeats 1100000
set_option maxRecDepth 1500

include ι hι ind hA hd old in
theorem mixed_second_finite (T : ArithmeticTheory) [T.Δ₁] [𝗜𝚺₁ ⪯ T]
    (hPA : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      ∀ p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class (V := V), p ∈ T.Δ₁Class)
    (hT : ∀ p ∈ T.Δ₁Class (V := M), (ℒₒᵣ).IsSentence p)
    (h0 : RelativeConsistent (cutBase (fullNext T)) (fun p : M => oracle.Evalb ![p]))
    {f : M} (hf : ∀ p ∈ f, prolongationAxiom scope S elementaryLeaf
      (fun q => cutoffCSLeafAxiom q ∨ cutoffGRAxiom T q) p) :
    RelativeConsistent (cutBase T) (fun p => p ∈ f) := by
  have ht : ∀ p ∈ T.Δ₁Class (V := M), p ∈ (cutBase (fullNext T)).Δ₁Class :=
    fun _ hp => lower_axiom_cutSuccessor T hT hp
  have ax : ∀ p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class (V := M), p ∈ (cutBase (fullNext T)).Δ₁Class :=
    fun p hp => ht p (hPA M p hp)
  have hU : ∀ q ∈ (cutBase (fullNext T)).Δ₁Class (V := M), L.IsSentence q :=
    fun _ hq => cutBase_sentential (fullNext T) hq
  exact mixed_finite_more_consistent (cutBase (fullNext T)) ax ι hι ind oracle hU hA h0 hd T hT ht scope S old
    (C := cutoffGRAxiom T)
    (fun _ _ hp => mixed_GR_leaf (cutBase (fullNext T)) ax ι hι ind oracle hU hA h0 hd T hPA f
      (guardedSat_accepted T f) hp) hf

include ι hι ind hA hd old in
theorem compactStage_second_finite (n : ℕ)
    (h0 : RelativeConsistent (cutBase (fullNext (compactStage n))) (fun p : M => oracle.Evalb ![p]))
    {f : M} (hf : ∀ p ∈ f, prolongationAxiom scope S elementaryLeaf
      (fun q => cutoffCSLeafAxiom q ∨ cutoffGRAxiom (compactStage n) q) p) :
    RelativeConsistent (cutBase (compactStage n)) (fun p => p ∈ f) := by
  letI : 𝗜𝚺₁ ⪯ compactStage n := WeakerThan.trans (𝓣 := 𝗣𝗔) inferInstance
    (WeakerThan.ofSubset (compactStage_containsPA n))
  exact mixed_second_finite ι hι ind oracle hA hd scope S old (compactStage n)
    (fun _ _ _ => compactStage_includes_PA n) (compactStage_sentential n) h0 hf

end TruthLib.RigidityArithmeticUpper.CutLanguage
