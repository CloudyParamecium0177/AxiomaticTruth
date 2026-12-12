import TruthLib.RigidityArithmeticUpperSatMergeInvariant
import TruthLib.RigidityArithmeticUpperSatSourcePoint

/-! Exact semantic base and successor of the two-polarity target
merge. This module formulates, but does not assume in a final
theorem, the induction hypothesis to be reified in the source. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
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
local notation "Sr" => sigmaRun U ι hι ind oracle
local notation "Pr" => piRun U ι hι ind oracle

include ax hDiag in
noncomputable def SigmaMerge (meet : Bool) (a : M) : Prop :=
  letI := Ar
  letI := Pm
  ∀ v w e f g r p q : D, PhaseAdmitted 0 (point a) v → PhaseAdmitted 0 (point a) w →
    MatrixMergeAgree meet v w e f g r p q →
    (Sr a (tags (schedule v w)) e r ↔ TruthOp meet (Sr a v f p) (Sr a w g q))

include ax hDiag in
noncomputable def PiMerge (meet : Bool) (a : M) : Prop :=
  letI := Ar
  letI := Pm
  ∀ v w e f g r p q : D, PhaseAdmitted 1 (point a) v → PhaseAdmitted 1 (point a) w →
    MatrixMergeAgree meet v w e f g r p q →
    (Pr a (tags (schedule v w)) e r ↔ TruthOp meet (Pr a v f p) (Pr a w g q))

local notation "SM" => SigmaMerge U ax ι hι ind oracle hU hA h0 hDiag
local notation "PM" => PiMerge U ax ι hι ind oracle hU hA h0 hDiag

theorem merge_zero (meet : Bool) : SM meet 0 ∧ PM meet 0 := by
  letI := Ar
  letI := Pm
  have MM (v w e f g r p q : D) (hv : v=0) (hw : w=0)
      (h : MatrixMergeAgree meet v w e f g r p q) :
      BoundedSatisfied e r ↔ TruthOp meet (BoundedSatisfied f p) (BoundedSatisfied g q) := by
    subst v w
    have hL : projectLeft (0:D) (0:D) (0:D) = 0 := len_zero_iff_eq_nil.mp (by simp)
    have hR : projectRight (0:D) (0:D) (0:D) = 0 := len_zero_iff_eq_nil.mp (by simp)
    simpa [hL,hR] using h 0 (by simp)
  have hp : point (0:M) = (0:D) := relativeCutPoint_zero U ax ι hι ind oracle hU hA h0 hDiag
  constructor
  · intro v w e f g r p q hv hw h
    have hv0 : v=0 := phaseAdmitted_zero (hp ▸ hv)
    have hw0 : w=0 := phaseAdmitted_zero (hp ▸ hw)
    simpa [sigmaRun_actual_zero U ax ι hι ind oracle hU hA h0 hDiag,hv0,hw0,schedule] using
      MM v w e f g r p q hv0 hw0 h
  · intro v w e f g r p q hv hw h
    have hv0 : v=0 := phaseAdmitted_zero (hp ▸ hv)
    have hw0 : w=0 := phaseAdmitted_zero (hp ▸ hw)
    simpa [piRun_actual_zero U ax ι hι ind oracle hU hA h0 hDiag,hv0,hw0,schedule] using
      MM v w e f g r p q hv0 hw0 h

theorem sigmaMerge_succ (meet : Bool) (a : M) (ih : PM meet a) : SM meet (a+1) := by
  letI := Ar
  letI := Pm
  intro v w e f g r p q hv hw h
  have hS : point (a+1) = point a+1 :=
    relativeCutPoint_succ U ax ι hι ind oracle hU hA h0 hDiag a
  have hP := phaseAdmitted_down (Or.inl ⟨rfl,rfl⟩) (hS ▸ hv)
  have hQ := phaseAdmitted_down (Or.inl ⟨rfl,rfl⟩) (hS ▸ hw)
  have Dn (uₗ uᵣ : D) (hₗ : len uₗ = run 0 v) (hᵣ : len uᵣ = run 0 w) :=
    ih (rest 0 v) (rest 0 w) (append (append uᵣ uₗ) e) (append uₗ f) (append uᵣ g) r p q hP hQ
      (matrixMergeAgree_step hv.2.1 hw.2.1 hₗ hᵣ h)
  simp only [sigmaRun_actual U ax ι hι ind oracle hU hA h0 hDiag,
    merge_run_exact hv.2.1,merge_tail_tags hv.2.1 hw.2.1]
  rw [show run (0:D) v+run (0:D) w = run (0:D) w+run (0:D) v by ac_rfl,exists_tuple_product]
  refine Iff.trans ?_ (exists_product_truthOp meet (run 0 v) (run 0 w)
    (fun u => Pr a (rest 0 v) (append u f) p) (fun u => Pr a (rest 0 w) (append u g) q))
  constructor
  · rintro ⟨uᵣ,uₗ,hᵣ,hₗ,hS⟩
    exact ⟨uₗ,uᵣ,hₗ,hᵣ,(Dn uₗ uᵣ hₗ hᵣ).mp hS⟩
  · rintro ⟨uₗ,uᵣ,hₗ,hᵣ,hS⟩
    exact ⟨uᵣ,uₗ,hᵣ,hₗ,(Dn uₗ uᵣ hₗ hᵣ).mpr hS⟩

theorem piMerge_succ (meet : Bool) (a : M) (ih : SM meet a) : PM meet (a+1) := by
  letI := Ar
  letI := Pm
  intro v w e f g r p q hv hw h
  have hS : point (a+1) = point a+1 :=
    relativeCutPoint_succ U ax ι hι ind oracle hU hA h0 hDiag a
  have hP := phaseAdmitted_down (Or.inr ⟨rfl,rfl⟩) (hS ▸ hv)
  have hQ := phaseAdmitted_down (Or.inr ⟨rfl,rfl⟩) (hS ▸ hw)
  have Dn (uₗ uᵣ : D) (hₗ : len uₗ = run 1 v) (hᵣ : len uᵣ = run 1 w) :=
    ih (rest 1 v) (rest 1 w) (append (append uᵣ uₗ) e) (append uₗ f) (append uᵣ g) r p q hP hQ
      (matrixMergeAgree_step hv.2.1 hw.2.1 hₗ hᵣ h)
  simp only [piRun_actual U ax ι hι ind oracle hU hA h0 hDiag,
    merge_run_exact hv.2.1,merge_tail_tags hv.2.1 hw.2.1]
  rw [show run (1:D) v+run (1:D) w = run (1:D) w+run (1:D) v by ac_rfl,forall_tuple_product]
  refine Iff.trans ?_ (forall_product_truthOp meet (run 1 v) (run 1 w)
    (fun u => Sr a (rest 1 v) (append u f) p) (fun u => Sr a (rest 1 w) (append u g) q))
  constructor
  · intro hS uₗ uᵣ hₗ hᵣ
    exact (Dn uₗ uᵣ hₗ hᵣ).mp (hS uᵣ uₗ hᵣ hₗ)
  · intro hS uᵣ uₗ hᵣ hₗ
    exact (Dn uₗ uᵣ hₗ hᵣ).mpr (hS uₗ uᵣ hₗ hᵣ)

end TruthLib.RigidityArithmeticUpper.SatBlock
