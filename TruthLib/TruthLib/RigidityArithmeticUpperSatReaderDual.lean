import TruthLib.RigidityArithmeticUpperSatMergeInduction
import TruthLib.RigidityArithmeticUpperSatPolarityTransition

/-! Exact negation polarity duality of the actual target block
readers on the admitted side. No duality outside the cutoff is
claimed, since both readers can reject unsupported prefixes. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def dualGuardFormula (sig : Bool) : ArithmeticSemisentence 5 :=
  “c v w p q. !(phaseAdmittedFormula sig) c v ∧ !flipGraph w v ∧ !(negGraph ℒₒᵣ) q p ∧
    !isBounded.sigma p ∧ !(isUFormula ℒₒᵣ).sigma p”

theorem eval_dualGuardFormula (sig : Bool) (c v w p q : M) :
    (dualGuardFormula sig).Evalb ![c,v,w,p,q] ↔
      PhaseAdmitted (if sig then 0 else 1) c v ∧ w = flip v ∧ q = neg ℒₒᵣ p ∧
        IsBounded p ∧ IsUFormula ℒₒᵣ p := by
  simp [dualGuardFormula,eval_phaseAdmittedFormula,flipGraph_iff,Matrix.comp_vecCons'']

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
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0
local notation "Sr" => sigmaRun U ι hι ind oracle
local notation "Pr" => piRun U ι hι ind oracle

include ax hDiag in
noncomputable def PhaseDual (sig : Bool) (a : M) : Prop :=
  letI := Ar
  letI := Pm
  ∀ v e p : D, PhaseAdmitted (if sig then 0 else 1) (point a) v → IsBounded p → IsUFormula ℒₒᵣ p →
    if sig then (Sr a v e p ↔ ¬ Pr a (flip v) e (neg ℒₒᵣ p))
    else (Pr a v e p ↔ ¬ Sr a (flip v) e (neg ℒₒᵣ p))

local notation "Du" => PhaseDual U ax ι hι ind oracle hU hA h0 hDiag

theorem phaseDual_zero (sig : Bool) : Du sig 0 := by
  letI := Ar
  letI := Pm
  intro v e p h hb hp
  have h₀ := relativeCutPoint_zero U ax ι hι ind oracle hU hA h0 hDiag
  have hv : v=0 := phaseAdmitted_zero (h₀ ▸ h)
  subst v
  have he := BoundedSatisfied.neg_iff (e := e) hb hp
  cases sig <;> simp [sigmaRun_actual_zero U ax ι hι ind oracle hU hA h0 hDiag,
    piRun_actual_zero U ax ι hι ind oracle hU hA h0 hDiag,he]

theorem phaseDual_succ (sig : Bool) (a : M) (ih : Du (!sig) a) : Du sig (a+1) := by
  letI := Ar
  letI := Pm
  intro v e p h hb hp
  have hₛ := relativeCutPoint_succ U ax ι hι ind oracle hU hA h0 hDiag a
  cases sig
  · let hb₀ : (((1:D)=0 ∧ (0:D)=1) ∨ ((1:D)=1 ∧ (0:D)=0)) := Or.inr ⟨rfl,rfl⟩
    have hd := phaseAdmitted_down hb₀ (hₛ ▸ h)
    change Pr (a+1) v e p ↔ ¬ Sr (a+1) (flip v) e (neg ℒₒᵣ p)
    rw [piRun_actual U ax ι hι ind oracle hU hA h0 hDiag,
      sigmaRun_actual U ax ι hι ind oracle hU hA h0 hDiag,
      run_flip_exact hb₀ h.1,rest_flip_exact hb₀ h.1]
    simp only [not_exists,not_and]
    apply forall_congr'; intro u
    apply imp_congr_right; intro _
    exact ih _ _ _ hd hb hp
  · let hb₀ : (((0:D)=0 ∧ (1:D)=1) ∨ ((0:D)=1 ∧ (1:D)=0)) := Or.inl ⟨rfl,rfl⟩
    have hd := phaseAdmitted_down hb₀ (hₛ ▸ h)
    change Sr (a+1) v e p ↔ ¬ Pr (a+1) (flip v) e (neg ℒₒᵣ p)
    rw [sigmaRun_actual U ax ι hι ind oracle hU hA h0 hDiag,
      piRun_actual U ax ι hι ind oracle hU hA h0 hDiag,
      run_flip_exact hb₀ h.1,rest_flip_exact hb₀ h.1,not_forall]
    apply exists_congr; intro u
    rw [Classical.not_imp]
    apply and_congr_right; intro _
    exact ih _ _ _ hd hb hp

include ax hDiag in
theorem codeReadoutFive_dualGuard (sig : Bool) (c v w p q : D) :
    letI := Ar
    letI := Pm
    (codeReadoutFive U ι oracle).Eval ![⌜dualGuardFormula sig⌝,c.val,v.val,w.val,p.val,q.val] Empty.elim ↔
      PhaseAdmitted (if sig then 0 else 1) c v ∧ w = flip v ∧ q = neg ℒₒᵣ p ∧
         IsBounded p ∧ IsUFormula ℒₒᵣ p := by
  letI := Ar
  letI := Pm
  rw [eval_codeReadoutFive U ι hι ind oracle]
  have h := relative_packed_old_quote U ι hι ind oracle hU hA h0 (dualGuardFormula sig) ![c,v,w,p,q]
  rw [←relativeCutORing_structure U ι hι ind oracle hU hA h0] at h
  exact h.trans (eval_dualGuardFormula sig c v w p q)

noncomputable def phaseDualFormula (sig : Bool) : Semisentence K 5 :=
  let R := runReadoutFormula U ι oracle sig
  let Q := runReadoutFormula U ι oracle (!sig)
  allRep U ι oracle (allRep U ι oracle (allRep U ι oracle (allRep U ι oracle
    (allRep U ι oracle (allRep U ι oracle
      ((pointReadoutFormula U ι oracle)/[#5,#6] 🡒 (codeReadoutFive U ι oracle)/[#10,#5,#4,#3,#1,#0] 🡒
        (R/[#6,#7,#8,#9,#4,#2,#1] 🡘 ∼(Q/[#6,#7,#8,#9,#3,#2,#0]))))))))

include hι ind in
omit [𝗘𝗤 CutLanguage.L ⪯ U] in
theorem eval_phaseDualFormula (sig : Bool) (a b s t z : M) :
    (phaseDualFormula U ι oracle sig).Evalb ![a,b,s,t,z] ↔
      ∀ c v w e p q : D,
        (pointReadoutFormula U ι oracle).Eval ![c.val,a] Empty.elim →
        (codeReadoutFive U ι oracle).Eval ![z,c.val,v.val,w.val,p.val,q.val] Empty.elim →
        (S (runProject sig (makeReader b s t a)) 3 (packNames 3 ![v.val,e.val,p.val]) ↔
          ¬ S (runProject (!sig) (makeReader b s t a)) 3 (packNames 3 ![w.val,e.val,q.val])) := by
  simp [phaseDualFormula,Semiformula.Evalb,eval_allRep U ι hι ind oracle,Semiformula.eval_substs,
    Matrix.comp_vecCons'',eval_runReadoutFormula U ι hι ind oracle]

include ax hDiag in
theorem eval_actual_phaseDualFormula (sig : Bool) (a : M) :
    (phaseDualFormula U ι oracle sig).Evalb
      ![a,⌜baseReader⌝,⌜sigmaGuard⌝,⌜piGuardNeg⌝,⌜dualGuardFormula sig⌝] ↔ Du sig a := by
  letI := Ar
  letI := Pm
  rw [eval_phaseDualFormula U ι hι ind oracle]
  simp only [pointReadoutFormula_iff U ι hι ind oracle hU hA h0,
    codeReadoutFive_dualGuard U ax ι hι ind oracle hU hA h0 hDiag]
  cases sig
  · change (∀ c v w e p q : D, c=point a → PhaseAdmitted 1 c v ∧ w=flip v ∧ q=neg ℒₒᵣ p ∧
        IsBounded p ∧ IsUFormula ℒₒᵣ p → (Pr a v e p ↔ ¬ Sr a w e q)) ↔ Du false a
    constructor
    · intro h v e p hv hb hp
      exact h (point a) v _ e p _ rfl ⟨hv,rfl,rfl,hb,hp⟩
    · rintro h c v w e p q rfl ⟨hv,rfl,rfl,hb,hp⟩
      exact h v e p hv hb hp
  · change (∀ c v w e p q : D, c=point a → PhaseAdmitted 0 c v ∧ w=flip v ∧ q=neg ℒₒᵣ p ∧
        IsBounded p ∧ IsUFormula ℒₒᵣ p → (Sr a v e p ↔ ¬ Pr a w e q)) ↔ Du true a
    constructor
    · intro h v e p hv hb hp
      exact h (point a) v _ e p _ rfl ⟨hv,rfl,rfl,hb,hp⟩
    · rintro h c v w e p q rfl ⟨hv,rfl,rfl,hb,hp⟩
      exact h v e p hv hb hp

noncomputable def readerDualFormula : Semisentence K 6 :=
  (phaseDualFormula U ι oracle true)/[#0,#1,#2,#3,#4] ⋏
    (phaseDualFormula U ι oracle false)/[#0,#1,#2,#3,#5]

theorem phaseDual_internal (a : M) : Du true a ∧ Du false a := by
  let V : Fin 5 → M := ![⌜baseReader⌝,⌜sigmaGuard⌝,⌜piGuardNeg⌝,
    ⌜dualGuardFormula true⌝,⌜dualGuardFormula false⌝]
  let F := readerDualFormula U ι oracle
  have h (i : M) : F.Evalb (i :> V) ↔ Du true i ∧ Du false i := by
    change (readerDualFormula U ι oracle).Evalb
      ![i,⌜baseReader⌝,⌜sigmaGuard⌝,⌜piGuardNeg⌝,⌜dualGuardFormula true⌝,⌜dualGuardFormula false⌝] ↔ _
    simp [readerDualFormula,Semiformula.eval_substs,Semiformula.Evalb,
      eval_actual_phaseDualFormula U ax ι hι ind oracle hU hA h0 hDiag,Matrix.comp_vecCons'']
  apply (h a).mp
  apply expandedInduct_params ind F V ?_ ?_ a
  · exact (h 0).mpr ⟨phaseDual_zero U ax ι hι ind oracle hU hA h0 hDiag true,
      phaseDual_zero U ax ι hι ind oracle hU hA h0 hDiag false⟩
  · intro i hi
    obtain ⟨hS,hP⟩ := (h i).mp hi
    exact (h (i+1)).mpr ⟨phaseDual_succ U ax ι hι ind oracle hU hA h0 hDiag true i hP,
      phaseDual_succ U ax ι hι ind oracle hU hA h0 hDiag false i hS⟩

end TruthLib.RigidityArithmeticUpper.SatBlock
