import TruthLib.RigidityArithmeticUpperSatCloseAmbient
import TruthLib.RigiditySatAssignmentState
import TruthLib.RigiditySatAssignmentPrefix

namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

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
local notation "S" => RelativeHenkinSatisfies U ι hι ind oracle
local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "Pm" => relativeCutPA U ax ι hι ind oracle hU hA h0 hDiag
local notation "Sr" => sigmaRun U ι hι ind oracle
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0
set_option linter.style.haveILetI false

/-- Effective satisfaction of the literal code at quotient p,e. -/
local notation "Lc" => literalCutSat U ι hι ind oracle

include ax hDiag in
/-- The same literal Sat stage reads a target assignment and its literal
native closed instance identically, for every internal formula. -/
theorem literalCutSat_close_all (a : M) (p e : D) :
    letI := Ar
    letI := Pm
    IsSemiformula ℒₒᵣ (len e) p →
      (Lc a p e ↔ Lc a (closeByAssignment p e) (0 : D)) := by
  letI := Ar
  letI := Pm
  intro hp
  have hcomp : closeState 0 e (compile (len e) p) = compile 0 (closeByAssignment p e) := by
    simpa [closeMatrixAmbient_zero] using compile_closeMatrixAmbient_state (k:=0) (e:=e) (p:=p) (by simpa using hp)
  have hview := (compile_stateView hp).1
  have hty : IsSemiformula ℒₒᵣ
      (len (π₁ (π₁ (compile (len e) p))) + len e)
      (π₂ (π₁ (compile (len e) p))) := by
    simpa only [add_comm] using hview.2.2
  have hr := (literalSat_run_close_ambient U ax ι hι ind oracle hU hA h0 hDiag a
      (π₁ (π₁ (compile (len e) p))) e (π₂ (π₁ (compile (len e) p))) hty hview.2.1).1
  unfold literalCutSat
  rw [relative_satA_actual U ax ι hι ind oracle hU hA h0 hDiag,
    relative_satA_actual U ax ι hι ind oracle hU hA h0 hDiag]
  simp only [show len (0 : D) = 0 by simp]
  refine and_congr (sigmaPullback_close_iff hp) ?_
  rw [←hcomp]
  simpa [closeState,closeCandidate] using hr

include ax hDiag in
theorem literalCutSat_default_instance_all (a : M) (p x : D) :
    letI := Ar
    letI := Pm
    IsSemiformula ℒₒᵣ 1 p →
      (Lc a p (adjoin x (0 : D)) ↔ Lc a (substs1 ℒₒᵣ (numeral x) p) (0 : D)) := by
  letI := Ar
  letI := Pm
  intro ht
  have hr := literalCutSat_close_all U ax ι hι ind oracle hU hA h0 hDiag a p (adjoin x 0)
    (by simpa using ht)
  simpa only [closeByAssignment_one] using hr

#print axioms literalCutSat_close_all
#print axioms literalCutSat_default_instance_all
end TruthLib.RigidityArithmeticUpper.SatBlock
