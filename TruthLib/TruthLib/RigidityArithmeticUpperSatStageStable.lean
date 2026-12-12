import TruthLib.RigidityArithmeticUpperSatMergeInduction

/-! Extra available blocks do not change actual reader truth on
prefixes already admitted at the smaller exact stage. The "extra
block" is a source-internal successor, not an external Nat stage. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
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
local notation "S" => RelativeHenkinSatisfies U ι hι ind oracle
local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "Pm" => relativeCutPA U ax ι hι ind oracle hU hA h0 hDiag
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0
local notation "Sr" => sigmaRun U ι hι ind oracle
local notation "Pr" => piRun U ι hι ind oracle

include ax hDiag in
noncomputable def PhaseStageStable (sig : Bool) (a : M) : Prop :=
  letI := Ar
  letI := Pm
  ∀ v e p : D, PhaseAdmitted (if sig then 0 else 1) (point a) v →
    if sig then (Sr (a+1) v e p ↔ Sr a v e p) else (Pr (a+1) v e p ↔ Pr a v e p)

local notation "PSt" => PhaseStageStable U ax ι hι ind oracle hU hA h0 hDiag

theorem phaseStage_zero (sig : Bool) : PSt sig 0 := by
  letI := Ar
  letI := Pm
  intro v e p h
  have h₀ := relativeCutPoint_zero U ax ι hι ind oracle hU hA h0 hDiag
  have hv : v=0 := phaseAdmitted_zero (h₀ ▸ h)
  subst v
  have hS := run_stable_empty U ax ι hι ind oracle hU hA h0 hDiag ((0:M)+1) e p
  have h₀ := run_stable_empty U ax ι hι ind oracle hU hA h0 hDiag (0:M) e p
  cases sig
  · exact hS.2.trans h₀.2.symm
  · exact hS.1.trans h₀.1.symm

theorem phaseStage_succ (sig : Bool) (a : M) (ih : PSt (!sig) a) : PSt sig (a+1) := by
  letI := Ar
  letI := Pm
  intro v e p h
  have hₛ := relativeCutPoint_succ U ax ι hι ind oracle hU hA h0 hDiag a
  cases sig
  · have hd := phaseAdmitted_down (Or.inr ⟨rfl,rfl⟩) (hₛ ▸ h)
    change (Pr (a+1+1) v e p ↔ Pr (a+1) v e p)
    simp only [piRun_actual U ax ι hι ind oracle hU hA h0 hDiag]
    apply forall_congr'; intro u
    apply imp_congr_right; intro _
    exact ih _ _ _ hd
  · have hd := phaseAdmitted_down (Or.inl ⟨rfl,rfl⟩) (hₛ ▸ h)
    change (Sr (a+1+1) v e p ↔ Sr (a+1) v e p)
    simp only [sigmaRun_actual U ax ι hι ind oracle hU hA h0 hDiag]
    apply exists_congr; intro u
    apply and_congr_right; intro _
    exact ih _ _ _ hd

noncomputable def packTwoReadout : ArithmeticSemisentence 4 :=
  “x n v w. n = 2 ∧ ∃ y, !ppairDef y w 0 ∧ !ppairDef x v y”

theorem eval_packTwoReadout (x n v w : M) :
    packTwoReadout.Eval ![x,n,v,w] Empty.elim ↔ n = 2 ∧ x = packNames 2 ![v,w] := by
  simp [packTwoReadout,packNames,Matrix.vecTail,Arithmetic.numeral_eq_natCast_app]

noncomputable def codeReadoutTwo : Semisentence K 3 :=
  ∃¹ ∃¹ ((Semiformula.lMap ι packTwoReadout)/[#1,#0,#3,#4] ⋏
    (relativeHenkinSatisfiesFormula U ι oracle)/[#2,#0,#1])

include hι ind in
omit [𝗘𝗤 CutLanguage.L ⪯ U] in
theorem eval_codeReadoutTwo (c v w : M) :
    (codeReadoutTwo U ι oracle).Eval ![c,v,w] Empty.elim ↔ S c 2 (packNames 2 ![v,w]) := by
  simp [codeReadoutTwo,Semiformula.eval_substs,eval_lift ι hι,eval_packTwoReadout,
    eval_relativeHenkinSatisfiesFormula U ι hι ind oracle,Matrix.comp_vecCons'']

include ax hDiag in
theorem codeReadoutTwo_admitted (sig : Bool) (c v : D) :
    letI := Ar
    letI := Pm
    (codeReadoutTwo U ι oracle).Eval ![⌜phaseAdmittedFormula sig⌝,c.val,v.val] Empty.elim ↔
      PhaseAdmitted (if sig then 0 else 1) c v := by
  letI := Ar
  letI := Pm
  rw [eval_codeReadoutTwo U ι hι ind oracle]
  have h := relative_packed_old_quote U ι hι ind oracle hU hA h0 (phaseAdmittedFormula sig) ![c,v]
  rw [←relativeCutORing_structure U ι hι ind oracle hU hA h0] at h
  exact h.trans (eval_phaseAdmittedFormula sig c v)

noncomputable def phaseStageFormula (sig : Bool) : Semisentence K 5 :=
  let R := runReadoutFormula U ι oracle sig
  let u := FirstOrder.Semiterm.lMap ι (‘#4 + 1’ : ClosedSemiterm ℒₒᵣ 9)
  allRep U ι oracle (allRep U ι oracle (allRep U ι oracle (allRep U ι oracle
    ((pointReadoutFormula U ι oracle)/[#3,#4] 🡒 (codeReadoutTwo U ι oracle)/[#8,#3,#2] 🡒
      (R/[u,#5,#6,#7,#2,#1,#0] 🡘 R/[#4,#5,#6,#7,#2,#1,#0])))))

include hι ind in
omit [𝗘𝗤 CutLanguage.L ⪯ U] in
theorem eval_phaseStageFormula (sig : Bool) (a b s t z : M) :
    (phaseStageFormula U ι oracle sig).Evalb ![a,b,s,t,z] ↔
      ∀ c v e p : D,
        (pointReadoutFormula U ι oracle).Eval ![c.val,a] Empty.elim →
        (codeReadoutTwo U ι oracle).Eval ![z,c.val,v.val] Empty.elim →
        (S (runProject sig (makeReader b s t (a+1))) 3 (packNames 3 ![v.val,e.val,p.val]) ↔
          S (runProject sig (makeReader b s t a)) 3 (packNames 3 ![v.val,e.val,p.val])) := by
  have hsucc (u : Fin 9 → M) :
      (FirstOrder.Semiterm.lMap ι (‘#4 + 1’ : ClosedSemiterm ℒₒᵣ 9)).val u Empty.elim = u 4+1 := by
    rw [FirstOrder.Semiterm.val_lMap,hι]
    simp [FirstOrder.Semiterm.Operator.val,FirstOrder.Semiterm.Operator.Add.add,FirstOrder.Semiterm.val_func]
    change Tarski.Structure.func (L := ℒₒᵣ) Language.One.one (![] : Fin 0 → M) = (1:M)
    simp
  simp [phaseStageFormula,Semiformula.Evalb,eval_allRep U ι hι ind oracle,Semiformula.eval_substs,
    Matrix.comp_vecCons'',eval_runReadoutFormula U ι hι ind oracle,hsucc]

include ax hDiag in
theorem eval_actual_phaseStageFormula (sig : Bool) (a : M) :
    (phaseStageFormula U ι oracle sig).Evalb
      ![a,⌜baseReader⌝,⌜sigmaGuard⌝,⌜piGuardNeg⌝,⌜phaseAdmittedFormula sig⌝] ↔ PSt sig a := by
  letI := Ar
  letI := Pm
  rw [eval_phaseStageFormula U ι hι ind oracle]
  simp only [pointReadoutFormula_iff U ι hι ind oracle hU hA h0,
    codeReadoutTwo_admitted U ax ι hι ind oracle hU hA h0 hDiag]
  cases sig
  · change (∀ c v e p : D, c=point a → PhaseAdmitted 1 c v →
      (Pr (a+1) v e p ↔ Pr a v e p)) ↔ PSt false a
    constructor
    · intro h v e p hv
      exact h (point a) v e p rfl hv
    · rintro h c v e p rfl hv
      exact h v e p hv
  · change (∀ c v e p : D, c=point a → PhaseAdmitted 0 c v →
      (Sr (a+1) v e p ↔ Sr a v e p)) ↔ PSt true a
    constructor
    · intro h v e p hv
      exact h (point a) v e p rfl hv
    · rintro h c v e p rfl hv
      exact h v e p hv

noncomputable def stageStableFormula : Semisentence K 6 :=
  (phaseStageFormula U ι oracle true)/[#0,#1,#2,#3,#4] ⋏
    (phaseStageFormula U ι oracle false)/[#0,#1,#2,#3,#5]

theorem phaseStage_stable (a : M) : PSt true a ∧ PSt false a := by
  let V : Fin 5 → M := ![⌜baseReader⌝,⌜sigmaGuard⌝,⌜piGuardNeg⌝,
    ⌜phaseAdmittedFormula true⌝,⌜phaseAdmittedFormula false⌝]
  let F := stageStableFormula U ι oracle
  have h (i : M) : F.Evalb (i :> V) ↔ PSt true i ∧ PSt false i := by
    change (stageStableFormula U ι oracle).Evalb
      ![i,⌜baseReader⌝,⌜sigmaGuard⌝,⌜piGuardNeg⌝,⌜phaseAdmittedFormula true⌝,
        ⌜phaseAdmittedFormula false⌝] ↔ _
    simp [stageStableFormula,Semiformula.eval_substs,Semiformula.Evalb,
      eval_actual_phaseStageFormula U ax ι hι ind oracle hU hA h0 hDiag,Matrix.comp_vecCons'']
  apply (h a).mp
  apply expandedInduct_params ind F V ?_ ?_ a
  · exact (h 0).mpr ⟨phaseStage_zero U ax ι hι ind oracle hU hA h0 hDiag true,
      phaseStage_zero U ax ι hι ind oracle hU hA h0 hDiag false⟩
  · intro i hi
    obtain ⟨hS,hP⟩ := (h i).mp hi
    exact (h (i+1)).mpr ⟨phaseStage_succ U ax ι hι ind oracle hU hA h0 hDiag true i hP,
      phaseStage_succ U ax ι hι ind oracle hU hA h0 hDiag false i hS⟩

end TruthLib.RigidityArithmeticUpper.SatBlock
