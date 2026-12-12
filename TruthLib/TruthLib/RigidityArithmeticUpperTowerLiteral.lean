import TruthLib.RigidityArithmeticUpperTowerNodes
import TruthLib.RigidityArithmeticUpperSatFixedOracleInduction
import TruthLib.RigidityArithmeticUpperSatUniversalFull
import TruthLib.RigidityArithmeticUpperSatNegInduction
import TruthLib.RigidityArithmeticUpperSatSimultaneousReg

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 750000

open RelativeHenkin CutLanguage
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- A fixed binary-reader induction scheme codes the *typed* truth
slice, including its false values at nonsentences. -/
theorem coded_of_fixed (S : M → M → Prop)
    (hi : letI := fixedSatStructure S
          M↓[FixedSatLanguage] ⊧* InductionScheme FixedSatLanguage (fun _ => True)) :
    LocallyCoded (fun p : M => (ℒₒᵣ).IsSentence p ∧ S p 0) := by
  let := fixedSatStructure S
  let := fixedSatStructure_oring S
  let B : Semisentence FixedSatLanguage 1 :=
    FirstOrder.Semiformula.lMap fixedSatInclusion (Arithmetic.Bootstrapping.isSentence ℒₒᵣ).sigma.val ⋏
      (FirstOrder.Semiformula.rel (.inr FixedSatRel.sat) ![#0,‘0’] : Semisentence FixedSatLanguage 1)
  let lt : Semisentence FixedSatLanguage 2 := FirstOrder.Semiformula.lMap fixedSatInclusion “x y. x < y”
  let bit : Semisentence FixedSatLanguage 2 := FirstOrder.Semiformula.lMap fixedSatInclusion “x y. x ∈ y”
  have hh := fixedSatStructure_reduct S
  apply locallyCoded_of_inductionScheme B lt bit ?_ ?_ ?_ hi
  · intro p
    simp [B,FirstOrder.Semiformula.Evalb,eval_lift fixedSatInclusion hh]
    intro; rfl
  · intro i j
    simp [lt,FirstOrder.Semiformula.Evalb,eval_lift fixedSatInclusion hh]
  · intro i j
    simp [bit,FirstOrder.Semiformula.Evalb,eval_lift fixedSatInclusion hh]

variable (U : Theory CutLanguage.L) [U.Δ₁] [𝗘𝗤 CutLanguage.L ⪯ U]
variable (ax : ∀ p : M, p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class → p ∈ U.Δ₁Class)
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hU : ∀ q ∈ U.Δ₁Class (V := M), CutLanguage.L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → CutLanguage.L.IsSentence q)
variable (h0 : RelativeConsistent (M := M) U (fun p : M => oracle.Evalb ![p]))
variable (hDiag : ArithmeticDiagramAccepted (M := M) oracle)
local notation "D" => RelativeDomain U ι hι ind oracle
local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "Pm" => relativeCutPA U ax ι hι ind oracle hU hA h0 hDiag
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0
local notation "Lc" => literalCutSat U ι hι ind oracle


include ax hU hA h0 hDiag in
theorem literal_laws (a : M) :
    letI := Ar
    letI := Pm
    Laws (point a) (Lc a) := by
  let := Ar
  let := Pm
  refine ⟨fun d => literalCutSat_boolean_of_parent U ax ι hι ind oracle hU hA h0 hDiag d a,?_,
    literalCutSat_exists_of_parent U ax ι hι ind oracle hU hA h0 hDiag a,
    literalCutSat_all_of_parent U ax ι hι ind oracle hU hA h0 hDiag a,?_,
    coded_of_fixed (Lc a) (literalCutSat_expanded_induction U ax ι hι ind oracle hU hA h0 a),
    literalCutSat_close_terms U ax ι hι ind oracle hU hA h0 hDiag a⟩
  · intro p e h
    have hn := literalCutSat_neg_of_both_admitted U ax ι hι ind oracle hU hA h0 hDiag a p e h.2.1 h.2.2
    exact ⟨fun hneg hpos => hn.mp hpos hneg,fun hnot => Classical.byContradiction fun h' => hnot (hn.mpr h')⟩
  · intro p e hb hs
    exact literalCutSat_bounded U ax ι hι ind oracle hU hA h0 hDiag a p e hs.1 hb

/-- The new node reads the *old* index a in the actual new model. -/
noncomputable def literal_node (a : M) : Node where
  carrier := D
  arith := Ar
  pa := Pm
  cut := point a
  sat := Lc a
  laws := literal_laws U ax ι hι ind oracle hU hA h0 hDiag a

end TruthLib.RigidityArithmeticUpper.Tower
