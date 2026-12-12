import TruthLib.RigidityArithmeticUpperSatReaderDual
import TruthLib.RigidityArithmeticUpperSatCompilerDual

/-! The literal Sat_a of the actual native negated input reads as
the complement of the admitted Π-normalized original input. -/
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

theorem sigmaPullback_neg_iff_pi {a n p : M} (hp : IsSemiformula ℒₒᵣ n p) :
    SigmaPullback a n (neg ℒₒᵣ p) ↔ PiPullback a n p := by
  have hV := compile_stateView hp
  simp [SigmaPullback,PiPullback,hp,hp.neg,compile_neg_swapDual hp,swapDual,dual_sigmaRank hV.2.1.1]

theorem sigmaPullback_neg_iff_pi' {a n p : M} (hp : IsSemiformula ℒₒᵣ n p) :
    PiPullback a n (neg ℒₒᵣ p) ↔ SigmaPullback a n p := by
  rw [←sigmaPullback_neg_iff_pi hp.neg,hp.isUFormula.neg_neg]

theorem piPullback_phase {a n p : M} (hp : PiPullback a n p) :
    PhaseAdmitted 1 a (π₁ (π₂ (compile n p))) := by
  have h := compile_stateView hp.1
  have hR := hp.2
  have hh : π₁ (π₂ (compile n p)) = 0 ∨ (π₁ (π₂ (compile n p))).[0] = 1 := h.2.2.2
  rw [piRank,ite_eq_left hh] at hR
  exact ⟨h.2.1.1,h.2.2.2,hR⟩

theorem sigmaPullback_phase {a n p : M} (hp : SigmaPullback a n p) :
    PhaseAdmitted 0 a (π₁ (π₁ (compile n p))) := by
  have h := compile_stateView hp.1
  have hR := hp.2
  have hh : (π₁ (π₁ (compile n p))).[0] = 0 := h.2.2.1
  rw [sigmaRank,ite_eq_left (Or.inr hh)] at hR
  exact ⟨h.1.1,Or.inr h.2.2.1,hR⟩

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
local notation "Pr" => piRun U ι hι ind oracle

include ax hDiag in
theorem literalCutSat_neg_pi (a : M) (p e : D) :
    letI := Ar
    letI := Pm
    PiPullback (point a) (len e) p →
      (Lc a (neg ℒₒᵣ p) e ↔
        ¬ Pr a (π₁ (π₂ (compile (len e) p))) e (π₂ (π₂ (compile (len e) p)))) := by
  letI := Ar
  letI := Pm
  intro hp
  have hS := (sigmaPullback_neg_iff_pi hp.1).mpr hp
  have hV := (compile_stateView hp.1).2.1
  have hd := (phaseDual_internal U ax ι hι ind oracle hU hA h0 hDiag a).2
    (π₁ (π₂ (compile (len e) p))) e (π₂ (π₂ (compile (len e) p)))
    (piPullback_phase hp) hV.2.1 hV.2.2.isUFormula
  unfold literalCutSat
  simp only [relative_satA_actual U ax ι hι ind oracle hU hA h0 hDiag,
    hS,true_and,compile_neg_swapDual hp.1,swapDual,pi₁_pair,pi₂_pair,dual,dualData]
  exact Iff.trans (by tauto) (not_congr hd).symm

include ax hDiag in
theorem literalCutSat_pi_neg (a : M) (p e : D) :
    letI := Ar
    letI := Pm
    SigmaPullback (point a) (len e) p →
      (Pr a (π₁ (π₂ (compile (len e) (neg ℒₒᵣ p)))) e
        (π₂ (π₂ (compile (len e) (neg ℒₒᵣ p)))) ↔ ¬ Lc a p e) := by
  letI := Ar
  letI := Pm
  intro hp
  have h := literalCutSat_neg_pi U ax ι hι ind oracle hU hA h0 hDiag a (neg ℒₒᵣ p) e
    ((sigmaPullback_neg_iff_pi' hp.1).mpr hp)
  rw [hp.1.isUFormula.neg_neg] at h
  exact Iff.trans (by tauto) (not_congr h).symm

end TruthLib.RigidityArithmeticUpper.SatBlock
