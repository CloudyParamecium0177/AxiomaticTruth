import TruthLib.RigidityArithmeticUpperSatBlockReadout
import TruthLib.RigidityArithmeticUpperSatCutoff
import TruthLib.RigidityArithmeticUpperRelativeEndEmbedding

/-! Reading the block guards in the actual target PA arithmetic. The
quotient's PA instance is derived from the accepted old arithmetic
diagram; it is not an assumption about its underlying representatives. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
set_option linter.style.haveILetI false
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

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
local notation "S" => RelativeHenkinSatisfies U ι hι ind oracle
local notation "N" => relativeModelStructure U ι hι ind oracle hU hA h0
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0

include ax hDiag in
theorem relativeCutPA :
    letI := relativeCutORing U ι hι ind oracle hU hA h0
    D↓[ℒₒᵣ] ⊧* 𝗣𝗔 := by
  letI := relativeCutORing U ι hι ind oracle hU hA h0
  rw [models_theory_iff]
  intro φ hφ
  have h := relative_cut_elementary_semantics U ax ι hι ind oracle hU hA h0 hDiag φ ![]
  rw [models_iff]
  change Semiformula.Evalb (s := (inferInstance : Tarski.Structure ℒₒᵣ D)) (![] : Fin 0 → D) φ
  have he : point ∘ (![] : Fin 0 → M) = (![] : Fin 0 → D) := by funext i; exact i.elim0
  rw [←he,relativeCutORing_structure U ι hι ind oracle hU hA h0]
  exact h.mpr (models_of_mem hφ)

local notation "Arit" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "Pamodel" => relativeCutPA U ax ι hι ind oracle hU hA h0 hDiag
local notation "Sr" => sigmaRun U ι hι ind oracle
local notation "Pr" => piRun U ι hι ind oracle

include ax hDiag in
theorem sigmaRun_actual (a : M) (v e p : D) :
    letI := Arit
    letI := Pamodel
    Sr (a+1) v e p ↔ ∃ u : D, len u = run 0 v ∧ Pr a (rest 0 v) (append u e) p := by
  letI := Arit
  letI := Pamodel
  rw [sigmaRun_succ U ι hι ind oracle hU hA h0]
  have hg (u w z : D) : Semiformula.Evalb (s := (N).lMap inclusion) ![z,w,u,v,e,p] sigmaGuard ↔
      Transition 0 v e u w z := by
    rw [←relativeCutORing_structure U ι hι ind oracle hU hA h0]
    exact eval_sigmaGuard z w u v e p
  simp only [hg,Transition,rest]
  constructor
  · rintro ⟨u,w,z,⟨hu,rfl,rfl⟩,ht⟩
    exact ⟨u,hu,ht⟩
  · rintro ⟨u,hu,ht⟩
    exact ⟨u,rest 0 v,append u e,⟨hu,rfl,rfl⟩,ht⟩

include ax hDiag in
theorem piRun_actual (a : M) (v e p : D) :
    letI := Arit
    letI := Pamodel
    Pr (a+1) v e p ↔ ∀ u : D, len u = run 1 v → Sr a (rest 1 v) (append u e) p := by
  letI := Arit
  letI := Pamodel
  rw [piRun_succ U ι hι ind oracle hU hA h0]
  have hg (u w z : D) : Semiformula.Evalb (s := (N).lMap inclusion) ![z,w,u,v,e,p] piGuardNeg ↔
      ¬ Transition 1 v e u w z := by
    rw [←relativeCutORing_structure U ι hι ind oracle hU hA h0]
    exact eval_piGuardNeg z w u v e p
  simp only [hg,Transition,rest,←imp_iff_not_or]
  constructor
  · intro h u hu
    exact h u _ _ ⟨hu,rfl,rfl⟩
  · intro h u w z hT
    obtain ⟨hu,rfl,rfl⟩ := hT
    exact h u hu

include ax hDiag in
theorem sigmaRun_actual_zero (v e p : D) :
    letI := Arit
    letI := Pamodel
    Sr 0 v e p ↔ v = 0 ∧ BoundedSatisfied e p := by
  letI := Arit
  letI := Pamodel
  rw [sigmaRun_zero U ι hι ind oracle hU hA h0,
    ←relativeCutORing_structure U ι hι ind oracle hU hA h0]
  exact eval_baseReader v e p

include ax hDiag in
theorem piRun_actual_zero (v e p : D) :
    letI := Arit
    letI := Pamodel
    Pr 0 v e p ↔ v = 0 ∧ BoundedSatisfied e p := by
  letI := Arit
  letI := Pamodel
  rw [piRun_zero U ι hι ind oracle hU hA h0,
    ←relativeCutORing_structure U ι hι ind oracle hU hA h0]
  exact eval_baseReader v e p

include ax hDiag in
theorem relative_satA_actual (a : M) (p e : D) :
    letI := Arit
    letI := Pamodel
    S (satCode a) 2 (packNames 2 ![p.val,e.val]) ↔
      SigmaPullback (point a) (len e) p ∧
        Sr a (π₁ (π₁ (compile (len e) p))) e (π₂ (π₁ (compile (len e) p))) := by
  letI := Arit
  letI := Pamodel
  change S (satCode a) 2 (ppair p.val (ppair e.val 0)) ↔ _
  rw [relative_satA_readout U ax ι hι ind oracle hU hA h0]
  have hg (v m : D) :
      Semiformula.Evalb (s := (N).lMap inclusion) ![point a,v,m,p,e] frontGraph.val ↔
        SigmaPullback (point a) (len e) p ∧
          v = π₁ (π₁ (compile (len e) p)) ∧ m = π₂ (π₁ (compile (len e) p)) := by
    rw [←relativeCutORing_structure U ι hι ind oracle hU hA h0]
    exact frontGraph_iff (point a) v m p e
  simp only [hg]
  constructor
  · rintro ⟨v,m,⟨h,rfl,rfl⟩,hs⟩
    exact ⟨h,hs⟩
  · rintro ⟨h,hs⟩
    exact ⟨_,_,⟨h,rfl,rfl⟩,hs⟩

end TruthLib.RigidityArithmeticUpper.SatBlock
