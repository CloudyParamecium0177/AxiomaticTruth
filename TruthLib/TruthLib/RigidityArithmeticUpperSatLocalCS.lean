import TruthLib.RigidityArithmeticUpperSatBinder
import TruthLib.RigidityArithmeticUpperSatRunInduction

/-! Two literal local CS validations of the actual compiled Sat code:
complete internally bounded matrices, and the genuine unrestricted
existential constructor outside the recognized bounded case. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem sigmaRank_le_cons_of_zero {v : M} (hv : v.[0]=0) :
    sigmaRank v ≤ sigmaRank (0 ∷ v) := by
  by_cases he : v = 0
  · simp [he,sigmaRank]
  · simp [sigmaRank,hv,blocks_adjoin,he]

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
noncomputable def literalCutSat (a : M) (p e : D) : Prop :=
  S (satCode a) 2 (packNames 2 ![p.val,e.val])

local notation "Lc" => literalCutSat U ι hι ind oracle

include ax hDiag in
theorem literalCutSat_bounded (a : M) (p e : D) :
    letI := Ar
    letI := Pm
    IsSemiformula ℒₒᵣ (len e) p → IsBounded p →
      (Lc a p e ↔ BoundedSatisfied e p) := by
  letI := Ar
  letI := Pm
  intro ht hb
  have hc := compile_bounded ht hb
  have hcut : SigmaPullback (point a) (len e) p := by
    refine ⟨ht,?_⟩
    simp [hc,leaf,sigmaRank]
  unfold literalCutSat
  rw [relative_satA_actual U ax ι hι ind oracle hU hA h0 hDiag]
  simp only [hcut,true_and,hc,leaf,pi₁_pair,pi₂_pair]
  exact (run_stable_empty U ax ι hι ind oracle hU hA h0 hDiag a e p).1

include ax hDiag in
theorem literalCutSat_nonbounded_exists (a : M) (p e : D) :
    letI := Ar
    letI := Pm
    IsSemiformula ℒₒᵣ (len e+1) p →
      ¬ IsBounded (^∃ p) →
      SigmaPullback (point (a+1)) (len e) (^∃ p) →
      (Lc (a+1) (^∃ p) e ↔ ∃ x : D, Lc (a+1) p (x ∷ e)) := by
  letI := Ar
  letI := Pm
  intro hP hnb hcut
  let v := π₁ (π₁ (compile (len e+1) p))
  let m := π₂ (π₁ (compile (len e+1) p))
  have hprefix : v.[0] = 0 := (compile_stateView hP).2.2.1
  have hc : compile (len e) (^∃ p) = bindSig (len e) (compile (len e+1) p) := by
    rw [compile_exs hP.isUFormula]
    simp [favorBounded,hnb]
  have hσ : π₁ (π₁ (compile (len e) (^∃ p))) = 0 ∷ v := by simp [hc,bindSig,prepend,v]
  have hπ : π₂ (π₁ (compile (len e) (^∃ p))) = m := by simp [hc,bindSig,prepend,m]
  have hchild : SigmaPullback (point (a+1)) (len e+1) p := by
    refine ⟨hP,?_⟩
    have hpar := hcut.2
    rw [hσ] at hpar
    have hl := sigmaRank_le_cons_of_zero (M := D) hprefix
    rcases hl with he | hl
    · exact he.symm ▸ hpar
    · rcases hpar with he | hpar
      · exact Or.inr (he ▸ hl)
      · exact Or.inr (Arithmetic.lt_trans _ _ _ hl hpar)
  unfold literalCutSat
  simp only [relative_satA_actual U ax ι hι ind oracle hU hA h0 hDiag,
    hcut,true_and,hσ,hπ,len_adjoin,hchild]
  exact sigmaRun_exists_cons U ax ι hι ind oracle hU hA h0 hDiag a v e m

end TruthLib.RigidityArithmeticUpper.SatBlock
