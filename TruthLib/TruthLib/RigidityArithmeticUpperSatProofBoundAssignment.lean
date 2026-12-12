import TruthLib.RigidityArithmeticUpperSatProofBase

/-! The capture check for the tuple term at a genuinely internally
arbitrary quantifier block length. Its actual bound-variable code
is free-name closed. Replacing all its bound slots by the actual
native fvar vector produces AlphaCentauri's tuple term verbatim. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def boundAssignmentBlueprint : PR.Blueprint 0 where
  zero := .mkSigma “y. !numeralGraph y 0”
  succ := .mkSigma “y ih n. ∃ f, !qqBvarDef f 0 ∧ ∃ s, !(termBShiftGraph ℒₒᵣ) s ih ∧
    !pTermCodeGraph y f s”

noncomputable def boundAssignmentConstruction : PR.Construction M boundAssignmentBlueprint where
  zero _ := numeral 0
  succ _ _ ih := pTermCode (^#0) (termBShift ℒₒᵣ ih)
  zero_defined := .mk fun v => by simp [boundAssignmentBlueprint]
  succ_defined := .mk fun v => by simp [boundAssignmentBlueprint]

noncomputable def boundAssignmentCode (k : M) : M := boundAssignmentConstruction.result ![] k

noncomputable def boundAssignmentGraph : 𝚺ᴬ₁.Semisentence 2 := boundAssignmentBlueprint.resultDef

instance boundAssignmentCode_definable : 𝚺ᴬ₁-Function₁ (boundAssignmentCode : M → M) :=
  (show 𝚺ᴬ₁-Function₁ (boundAssignmentCode : M → M) via boundAssignmentGraph from .mk fun v => by
    simp [boundAssignmentCode,boundAssignmentGraph,boundAssignmentConstruction.result_defined_iff]; rfl).to_definable

@[simp] theorem boundAssignmentCode_zero : boundAssignmentCode (0:M) = numeral 0 := by
  simp [boundAssignmentCode,boundAssignmentConstruction]

@[simp] theorem boundAssignmentCode_succ (k : M) :
    boundAssignmentCode (k+1) = pTermCode (^#0) (termBShift ℒₒᵣ (boundAssignmentCode k)) := by
  simp [boundAssignmentCode,boundAssignmentConstruction]

theorem pTermCode_semis {k t u : M} (ht : IsSemiterm ℒₒᵣ k t) (hu : IsSemiterm ℒₒᵣ k u) :
    IsSemiterm ℒₒᵣ k (pTermCode t u) := by
  simp [pTermCode,qqAdd,qqMul,ht,hu,numeral_semiterm]

private theorem pterm_Add_uterm {t u : M} (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    IsUTerm ℒₒᵣ (qqAdd t u) := by simp [qqAdd,ht,hu]
private theorem pterm_Mul_uterm {t u : M} (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    IsUTerm ℒₒᵣ (qqMul t u) := by simp [qqMul,ht,hu]

theorem pTermCode_termShift {t u : M} (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    termShift ℒₒᵣ (pTermCode t u) = pTermCode (termShift ℒₒᵣ t) (termShift ℒₒᵣ u) := by
  have ha {s v : M} (hs : IsUTerm ℒₒᵣ s) (hv : IsUTerm ℒₒᵣ v) :
      termShift ℒₒᵣ (s ^+ v) = termShift ℒₒᵣ s ^+ termShift ℒₒᵣ v := by
    rw [qqAdd,termShift_func (by simp) (by simp [hs,hv]),termShiftVec_cons₂ hs hv]
    rfl
  have hm {s v : M} (hs : IsUTerm ℒₒᵣ s) (hv : IsUTerm ℒₒᵣ v) :
      termShift ℒₒᵣ (s ^* v) = termShift ℒₒᵣ s ^* termShift ℒₒᵣ v := by
    rw [qqMul,termShift_func (by simp) (by simp [hs,hv]),termShiftVec_cons₂ hs hv]
    rfl
  have hR := pterm_Add_uterm ht hu
  have hM := pterm_Mul_uterm hR hR
  rw [pTermCode,ha (pterm_Add_uterm hM hu) (numeral_uterm 1),ha hM hu,hm hR hR,
    ha ht hu, numeral_shift]
  rfl

theorem pTermCode_termSubst {n m t u v : M} (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u)
    (hV : IsSemitermVec ℒₒᵣ n m v) :
    termSubst ℒₒᵣ v (pTermCode t u) = pTermCode (termSubst ℒₒᵣ v t) (termSubst ℒₒᵣ v u) := by
  have ha {s w : M} (hs : IsUTerm ℒₒᵣ s) (hw : IsUTerm ℒₒᵣ w) :
      termSubst ℒₒᵣ v (s ^+ w) = termSubst ℒₒᵣ v s ^+ termSubst ℒₒᵣ v w := by
    rw [qqAdd,termSubst_func (by simp) (by simp [hs,hw]),termSubstVec_cons₂ hs hw]
    rfl
  have hm {s w : M} (hs : IsUTerm ℒₒᵣ s) (hw : IsUTerm ℒₒᵣ w) :
      termSubst ℒₒᵣ v (s ^* w) = termSubst ℒₒᵣ v s ^* termSubst ℒₒᵣ v w := by
    rw [qqMul,termSubst_func (by simp) (by simp [hs,hw]),termSubstVec_cons₂ hs hw]
    rfl
  have hR := pterm_Add_uterm ht hu
  have hM := pterm_Mul_uterm hR hR
  rw [pTermCode,ha (pterm_Add_uterm hM hu) (numeral_uterm 1),ha hM hu,hm hR hR,
    ha ht hu, numeral_substs hV]
  rfl

theorem boundAssignmentCode_closed (k : M) :
    (ℒₒᵣ).IsClosedSemiterm k (boundAssignmentCode k) := by
  suffices ∀ k : M, IsSemiterm ℒₒᵣ k (boundAssignmentCode k) ∧
      termShift ℒₒᵣ (boundAssignmentCode k) = boundAssignmentCode k
    from .of_termShift_eq (this k).1 (this k).2
  intro k
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simpa only [boundAssignmentCode_zero] using And.intro (numeral_semiterm (0:M) 0) (numeral_shift (0:M))
  case succ k ih =>
    rw [boundAssignmentCode_succ]
    have h := ih.1.termBShift
    refine ⟨pTermCode_semis (by simp) h,?_⟩
    rw [pTermCode_termShift (by simp) h.isUTerm,termShift_bvar,←termBShift_termShift ih.1,ih.2]

theorem boundAssignment_fvar_roundtrip (k : M) :
    termSubst ℒₒᵣ (fvarVec k) (boundAssignmentCode k) = assignmentCode k := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih =>
    have h := (boundAssignmentCode_closed k).isSemiterm
    have he := termShift_termSubsts h (isSemitermVec_fvarVec k 0)
    rw [(boundAssignmentCode_closed k).termShift_eq,ih] at he
    rw [boundAssignmentCode_succ,assignmentCode_succ,pTermCode_termSubst (by simp) h.termBShift.isUTerm
      (isSemitermVec_fvarVec (k+1) 0), ←adjoin_termShiftVec_fvarVec k,termSubst_bvar,nth_adjoin_zero,
      substs_cons_bShift h,←he]

end TruthLib.RigidityArithmeticUpper.SatBlock
