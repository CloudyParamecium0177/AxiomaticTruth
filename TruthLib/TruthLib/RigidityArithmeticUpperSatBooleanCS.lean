import TruthLib.RigidityArithmeticUpperSatMergeInduction

/-! Both actual Boolean clauses at the fixed literal `satCode a`,
on admitted operands. The parent cutoff follows for the same actual
compiler and is not replaced by a larger complexity bound. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def boolCode (meet : Bool) (p q : M) := if meet then p ^⋏ q else p ^⋎ q

theorem boolCode_wellFormed (meet : Bool) {n p q : M} (hp : IsSemiformula ℒₒᵣ n p)
    (hq : IsSemiformula ℒₒᵣ n q) : IsSemiformula ℒₒᵣ n (boolCode meet p q) := by
  cases meet <;> simp [boolCode,hp,hq]

theorem boolCode_compile (meet : Bool) {n p q : M} (hp : IsSemiformula ℒₒᵣ n p)
    (hq : IsSemiformula ℒₒᵣ n q) :
    compile n (boolCode meet p q) =
      favorBounded (boolCode meet p q) (joins meet n (compile n p) (compile n q)) := by
  cases meet
  · exact compile_or hp.isUFormula hq.isUFormula
  · exact compile_and hp.isUFormula hq.isUFormula

theorem sigmaPullback_boolean (meet : Bool) {a n p q : M}
    (hp : SigmaPullback a n p) (hq : SigmaPullback a n q) :
    SigmaPullback a n (boolCode meet p q) := by
  have hf := boolCode_wellFormed meet hp.1 hq.1
  refine ⟨hf,?_⟩
  rw [boolCode_compile meet hp.1 hq.1]
  by_cases h : IsBounded (boolCode meet p q)
  · simp [favorBounded,h,leaf,sigmaRank]
  · have hP := compile_stateView hp.1
    have hQ := compile_stateView hq.1
    simpa only [favorBounded,ite_eq_right h,joins,pi₁_pair] using
      sigJoin_rank meet hP.1 hQ.1 hP.2.2.1 hQ.2.2.1 hp.2 hq.2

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
local notation "Sr" => sigmaRun U ι hι ind oracle

include ax hDiag in
theorem literalCutSat_boolean (meet : Bool) (a : M) (p q e : D) :
    letI := Ar
    letI := Pm
    SigmaPullback (point a) (len e) p → SigmaPullback (point a) (len e) q →
      (Lc a (boolCode meet p q) e ↔ TruthOp meet (Lc a p e) (Lc a q e)) := by
  letI := Ar
  letI := Pm
  intro hp hq
  have hparent := sigmaPullback_boolean meet hp hq
  by_cases hb : IsBounded (boolCode meet p q)
  · have hb' : IsBounded p ∧ IsBounded q := by cases meet <;> simpa [boolCode] using hb
    rw [literalCutSat_bounded U ax ι hι ind oracle hU hA h0 hDiag a (boolCode meet p q) e hparent.1 hb,
      literalCutSat_bounded U ax ι hι ind oracle hU hA h0 hDiag a p e hp.1 hb'.1,
      literalCutSat_bounded U ax ι hι ind oracle hU hA h0 hDiag a q e hq.1 hb'.2]
    cases meet
    · exact BoundedSatisfied.or_iff hb'.1 hp.1.isUFormula hb'.2 hq.1.isUFormula
    · exact BoundedSatisfied.and_iff
  · let v := π₁ (π₁ (compile (len e) p))
    let w := π₁ (π₁ (compile (len e) q))
    let u := π₂ (π₁ (compile (len e) p))
    let z := π₂ (π₁ (compile (len e) q))
    have hP := compile_stateView hp.1
    have hQ := compile_stateView hq.1
    have hv := hp.2
    have hw := hq.2
    have hvEq : sigmaRank (π₁ (π₁ (compile (len e) p))) = blocks v := by
      change sigmaRank v = blocks v
      rw [sigmaRank,ite_eq_left (Or.inr (show v.[0]=0 from hP.2.2.1))]
    have hwEq : sigmaRank (π₁ (π₁ (compile (len e) q))) = blocks w := by
      change sigmaRank w = blocks w
      rw [sigmaRank,ite_eq_left (Or.inr (show w.[0]=0 from hQ.2.2.1))]
    rw [hvEq] at hv
    rw [hwEq] at hw
    have hphaseP : PhaseAdmitted 0 (point a) v := ⟨hP.1.1,Or.inr hP.2.2.1,hv⟩
    have hphaseQ : PhaseAdmitted 0 (point a) w := ⟨hQ.1.1,Or.inr hQ.2.2.1,hw⟩
    have hmP : IsSemiformula ℒₒᵣ (len v+len e) u := by simpa [add_comm] using hP.1.2.2
    have hmQ : IsSemiformula ℒₒᵣ (len w+len e) z := by simpa [add_comm] using hQ.1.2.2
    have hmerge := (run_merge_internal U ax ι hι ind oracle hU hA h0 hDiag meet a).1
      v w e e e (mergeMatrix meet v w (len e) u z) u z hphaseP hphaseQ
        (matrixMergeAgree_initial meet hmP hmQ hP.1.2.1 hQ.1.2.1)
    have hc : π₁ (compile (len e) (boolCode meet p q)) =
        ⟪tags (schedule v w),mergeMatrix meet v w (len e) u z⟫ := by
      rw [boolCode_compile meet hp.1 hq.1]
      simp only [favorBounded,ite_eq_right hb,joins,pi₁_pair,sigJoin,joinData,v,w,u,z,mergeBody,mergeMatrix]
    unfold literalCutSat
    simp only [relative_satA_actual U ax ι hι ind oracle hU hA h0 hDiag,hparent,hp,hq,true_and,hc,
      pi₁_pair,pi₂_pair]
    exact hmerge

end TruthLib.RigidityArithmeticUpper.SatBlock
