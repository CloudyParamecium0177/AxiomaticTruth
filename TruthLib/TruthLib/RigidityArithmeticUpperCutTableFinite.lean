import TruthLib.RigidityArithmeticUpperCutTableLeaf
import TruthLib.RigidityArithmeticUpperCutGR
import TruthLib.RigidityArithmeticUpperCutLowerStage
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

variable (U : Theory L) [U.Δ₁] [𝗘𝗤 L ⪯ U]
variable (ax : ∀ p : M, p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class → p ∈ U.Δ₁Class)
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hU : ∀ q ∈ U.Δ₁Class (V := M), L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → L.IsSentence q)
variable (h0 : RelativeConsistent (M := M) U (fun p : M => oracle.Evalb ![p]))
local notation "Hh" => RelativeHenkinSet U ι hι ind oracle
local notation "Dh" => RelativeDomain U ι hι ind oracle

open SatBlock
local notation "Sh" => RelativeHenkinSatisfies U ι hι ind oracle

local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "vv" => cutInterpTermValue U ax ι hι ind oracle hU hA h0
local notation "Lc" => literalCutSat U ι hι ind oracle
set_option linter.style.haveILetI false
local notation "NN" => relativeModelStructure U ι hι ind oracle hU hA h0
local notation "Rv" => relativeTermValue U ι hι ind oracle hU hA h0
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0
local notation "tr" => cutTableTranslate
variable (hd : ArithmeticDiagramAccepted (M := M) oracle)
variable (T : ArithmeticTheory) [T.Δ₁]
variable (hT : ∀ p ∈ T.Δ₁Class (V := M), (ℒₒᵣ).IsSentence p)
variable (ht : ∀ p ∈ T.Δ₁Class (V := M), p ∈ U.Δ₁Class)
variable (scope : M → Prop) (S : M → M → Prop)
variable (old : ∀ p, oldDiagram (L := ℒₒᵣ) scope S p → oracle.Evalb ![p])

include ax hU hA h0 hd hT ht old in
theorem mixed_finite_more_consistent {C : M → Prop} {f : M}
    (hc : ∀ p ∈ f, C p → Hh (tr f p))
    (hf : ∀ p ∈ f, prolongationAxiom scope S elementaryLeaf (fun q => cutoffCSLeafAxiom q ∨ C q) p) :
    RelativeConsistent (cutBase T) (fun p => p ∈ f) := by
  apply cutProof_finite_consistent U ax ι hι ind oracle hU hA h0 f (cutBase T)
  intro p hp
  rcases hp with h|h
  · exact ⟨cutBase_sentential T h, mixed_base_leaf U ax ι hι ind oracle hU hA h0 f T hT ht h⟩
  have ha := hf p h
  refine ⟨prolongationAxiom_sentential ha,?_⟩
  rcases ha with ho | ⟨_,he|hs|hx⟩ | hb
  · exact mixed_old_leaf U ax ι hι ind oracle hU hA h0 f old ho
  · exact mixed_elementary_leaf U ax ι hι ind oracle hU hA h0 hd f he
  · exact mixed_CS_leaf U ax ι hι ind oracle hU hA h0 hd f hs
  · exact hc p h hx
  · obtain ⟨b,rfl⟩ := (aboveOldAxiom_iff p).mp hb
    exact (cutTable_aboveOld U ax ι hι ind oracle hU hA h0 hd f b).mpr
      ((lt_aboveOld b).trans (lt_of_mem h))

/- Finite M-coded support, without the reflection leaf. -/
include ι hι ind ax hU hA h0 hd hT ht old in
theorem mixed_finite_CS_consistent {f : M}
    (hf : ∀ p ∈ f, prolongationAxiom scope S elementaryLeaf cutoffCSLeafAxiom p) :
    RelativeConsistent (cutBase T) (fun p => p ∈ f) := by
  apply mixed_finite_more_consistent U ax ι hι ind oracle hU hA h0 hd T hT ht scope S old
    (C := fun _ => False) (fun _ _ h => False.elim h)
  simpa only [or_false] using hf

end TruthLib.RigidityArithmeticUpper.CutLanguage
