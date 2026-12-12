import TruthLib.RigidityArithmeticUpperSatCSInherit
import TruthLib.RigidityArithmeticUpperSatLiteralDual
import TruthLib.RigidityArithmeticUpperSatStageStable

/-! Exact local cases for an eventual target structural induction that
will identify the actual unary negation of the literal Sat_a.
Quantifier cases do not assume a simultaneous induction hypothesis
at another target stage. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem piPullback_raise {a n p : M} (h : PiPullback a n p) : PiPullback (a+1) n p :=
  ⟨h.1,h.2.trans (lt_add_one _).le⟩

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
theorem literalCutSat_all_not_neg (a : M) (p e : D) :
    letI := Ar
    letI := Pm
    SigmaPullback (point (a+1)) (len e) (^∀ p) → ¬ IsBounded (^∀ p) →
      (Lc (a+1) (^∀ p) e ↔ ∀ x : D, ¬ Lc (a+1) (neg ℒₒᵣ p) (x ∷ e)) := by
  letI := Ar
  letI := Pm
  intro h hb
  have hp := IsSemiformula.all.mp h.1
  have hₛ := relativeCutPoint_succ U ax ι hι ind oracle hU hA h0 hDiag a
  have hpp : PiPullback (point a) (len e+1) p :=
    sigmaPullback_all_child_pi hb (hₛ ▸ h)
  rw [literalCutSat_nonbounded_all_pi U ax ι hι ind oracle hU hA h0 hDiag a p e hp hb h]
  apply forall_congr'
  intro x
  have hpp' : PiPullback (point a) (len (x ∷ e)) p := by simpa only [len_adjoin] using hpp
  have hh : PiPullback (point (a+1)) (len (x ∷ e)) p := hₛ.symm ▸ piPullback_raise hpp'
  rw [literalCutSat_neg_pi U ax ι hι ind oracle hU hA h0 hDiag (a+1) p (x ∷ e) hh,not_not]
  simp only [hpp',true_and]
  exact ((phaseStage_stable U ax ι hι ind oracle hU hA h0 hDiag a).2
    _ _ _ (piPullback_phase hpp')).symm

include ax hDiag in
theorem literalCutSat_neg_bounded (a : M) (p e : D) :
    letI := Ar
    letI := Pm
    IsSemiformula ℒₒᵣ (len e) p → IsBounded p →
      (Lc a p e ↔ ¬ Lc a (neg ℒₒᵣ p) e) := by
  letI := Ar
  letI := Pm
  intro hp hb
  rw [literalCutSat_bounded U ax ι hι ind oracle hU hA h0 hDiag a p e hp hb,
    literalCutSat_bounded U ax ι hι ind oracle hU hA h0 hDiag a _ e hp.neg (hb.neg hp.isUFormula),
    BoundedSatisfied.neg_iff hb hp.isUFormula,not_not]

include ax hDiag in
theorem literalCutSat_neg_ex (a : M) (p e : D) :
    letI := Ar
    letI := Pm
    SigmaPullback (point a) (len e) (^∃p) → SigmaPullback (point a) (len e) (neg ℒₒᵣ (^∃p)) →
      (Lc a (^∃p) e ↔ ¬ Lc a (neg ℒₒᵣ (^∃p)) e) := by
  letI := Ar
  letI := Pm
  intro h hn
  by_cases hb : IsBounded (^∃p)
  · exact literalCutSat_neg_bounded U ax ι hι ind oracle hU hA h0 hDiag a _ e h.1 hb
  rcases zero_or_succ a with rfl | ⟨a,rfl⟩
  · rw [relativeCutPoint_zero U ax ι hι ind oracle hU hA h0 hDiag] at h
    exact (nonbounded_ex_not_at_zero hb h).elim
  · have hp := (IsSemiformula.exs.mp h.1).isUFormula
    have hnb : ¬IsBounded (neg ℒₒᵣ (^∃ p)) := by
      intro he
      have hw := he.neg h.1.isUFormula.neg
      exact hb (by simpa only [h.1.isUFormula.neg_neg] using hw)
    rw [neg_ex hp] at hn hnb ⊢
    rw [literalCutSat_exists_of_parent U ax ι hι ind oracle hU hA h0 hDiag (a+1) p e h,
      literalCutSat_all_not_neg U ax ι hι ind oracle hU hA h0 hDiag a _ e hn hnb,
      hp.neg_neg]
    simp

include ax hDiag in
theorem literalCutSat_neg_all (a : M) (p e : D) :
    letI := Ar
    letI := Pm
    SigmaPullback (point a) (len e) (^∀p) → SigmaPullback (point a) (len e) (neg ℒₒᵣ (^∀p)) →
      (Lc a (^∀p) e ↔ ¬ Lc a (neg ℒₒᵣ (^∀p)) e) := by
  letI := Ar
  letI := Pm
  intro h hn
  by_cases hb : IsBounded (^∀p)
  · exact literalCutSat_neg_bounded U ax ι hι ind oracle hU hA h0 hDiag a _ e h.1 hb
  rcases zero_or_succ a with rfl | ⟨a,rfl⟩
  · rw [relativeCutPoint_zero U ax ι hι ind oracle hU hA h0 hDiag] at h
    exact (nonbounded_all_not_at_zero hb h).elim
  · have hp := (IsSemiformula.all.mp h.1).isUFormula
    rw [neg_all hp] at hn ⊢
    rw [literalCutSat_all_not_neg U ax ι hι ind oracle hU hA h0 hDiag a p e h hb,
      literalCutSat_exists_of_parent U ax ι hι ind oracle hU hA h0 hDiag (a+1) _ e hn,
      not_exists]

end TruthLib.RigidityArithmeticUpper.SatBlock
