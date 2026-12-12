import TruthLib.RigidityArithmeticUpperSatRankBalance
import TruthLib.RigidityArithmeticUpperSatNegInduction

/-! The actual unchanged-cutoff literal Sat_a universal clause, using
the true target assignment extension and only admission of the
actual parent. No additional child rank assumption is imposed. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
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

include ax hDiag in
theorem literalCutSat_all_of_parent (a : M) (p e : D) :
    letI := Ar
    letI := Pm
    SigmaPullback (point a) (len e) (^∀ p) →
      (Lc a (^∀ p) e ↔ ∀ x : D, Lc a p (x ∷ e)) := by
  letI := Ar
  letI := Pm
  intro h
  have hp := IsSemiformula.all.mp h.1
  by_cases hb : IsBounded (^∀ p)
  · exact literalCutSat_bounded_all U ax ι hι ind oracle hU hA h0 hDiag a p e hp hb
  rcases zero_or_succ a with rfl | ⟨a,rfl⟩
  · rw [relativeCutPoint_zero U ax ι hι ind oracle hU hA h0 hDiag] at h
    exact (nonbounded_all_not_at_zero hb h).elim
  · have hₛ := relativeCutPoint_succ U ax ι hι ind oracle hU hA h0 hDiag a
    have hpos := sigmaPullback_all_child h
    have hpi : PiPullback (point a) (len e+1) p := sigmaPullback_all_child_pi hb (hₛ ▸ h)
    have hneg : SigmaPullback (point (a+1)) (len e+1) (neg ℒₒᵣ p) :=
      (sigmaPullback_neg_iff_pi hp).mpr (hₛ.symm ▸ piPullback_raise hpi)
    rw [literalCutSat_all_not_neg U ax ι hι ind oracle hU hA h0 hDiag a p e h hb]
    apply forall_congr'
    intro x
    have hpos' : SigmaPullback (point (a+1)) (len (x ∷ e)) p := by
      simpa only [len_adjoin] using hpos
    have hneg' : SigmaPullback (point (a+1)) (len (x ∷ e)) (neg ℒₒᵣ p) := by
      simpa only [len_adjoin] using hneg
    exact (literalCutSat_neg_of_both_admitted U ax ι hι ind oracle hU hA h0 hDiag (a+1) p (x ∷ e) hpos' hneg').symm

end TruthLib.RigidityArithmeticUpper.SatBlock
