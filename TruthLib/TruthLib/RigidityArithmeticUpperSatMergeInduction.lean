import TruthLib.RigidityArithmeticUpperSatMergeGraph

/-! Through standard source reification plus expanded-source induction,
the actual literal reader validates the authentic blockwise Boolean
merge at the exact admitted cutoff. -/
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

noncomputable def packTenReadout : ArithmeticSemisentence 12 :=
  “x n c o v w e f g r p q. n = ↑(10:ℕ) ∧ ∃ a b i j k l m u z,
    !ppairDef a q 0 ∧ !ppairDef b p a ∧ !ppairDef i r b ∧ !ppairDef j g i ∧
    !ppairDef k f j ∧ !ppairDef l e k ∧ !ppairDef m w l ∧ !ppairDef u v m ∧
    !ppairDef z o u ∧ !ppairDef x c z”

theorem eval_packTenReadout (x n c o v w e f g r p q : M) :
    packTenReadout.Eval ![x,n,c,o,v,w,e,f,g,r,p,q] Empty.elim ↔
      n = 10 ∧ x = packNames 10 ![c,o,v,w,e,f,g,r,p,q] := by
  simp [packTenReadout,packNames,Matrix.vecTail,Arithmetic.numeral_eq_natCast_app]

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
local notation "SM" => SigmaMerge U ax ι hι ind oracle hU hA h0 hDiag
local notation "PM" => PiMerge U ax ι hι ind oracle hU hA h0 hDiag

noncomputable def codeReadoutTen : Semisentence K 11 :=
  let X := Semiformula.lMap ι packTenReadout
  ∃¹ ∃¹ (X/[#1,#0,#3,#4,#5,#6,#7,#8,#9,#10,#11,#12] ⋏
    (relativeHenkinSatisfiesFormula U ι oracle)/[#2,#0,#1])

include hι ind in
omit [𝗘𝗤 CutLanguage.L ⪯ U] in
theorem eval_codeReadoutTen (z c o v w e f g r p q : M) :
    (codeReadoutTen U ι oracle).Eval ![z,c,o,v,w,e,f,g,r,p,q] Empty.elim ↔
      S z 10 (packNames 10 ![c,o,v,w,e,f,g,r,p,q]) := by
  simp [codeReadoutTen,Semiformula.eval_substs,eval_lift ι hι,eval_packTenReadout,
    eval_relativeHenkinSatisfiesFormula U ι hι ind oracle,Matrix.comp_vecCons'']

include ax hDiag in
theorem codeReadoutTen_guard (meet sig : Bool) (c o v w e f g r p q : D) :
    letI := Ar
    letI := Pm
    (codeReadoutTen U ι oracle).Eval
      ![⌜guardMergeFormula meet sig⌝,c.val,o.val,v.val,w.val,e.val,f.val,g.val,r.val,p.val,q.val] Empty.elim ↔
      o = tags (schedule v w) ∧ PhaseAdmitted (if sig then 0 else 1) c v ∧
        PhaseAdmitted (if sig then 0 else 1) c w ∧ MatrixMergeAgree meet v w e f g r p q := by
  letI := Ar
  letI := Pm
  rw [eval_codeReadoutTen U ι hι ind oracle]
  have h := relative_packed_old_quote U ι hι ind oracle hU hA h0 (guardMergeFormula meet sig)
    ![c,o,v,w,e,f,g,r,p,q]
  rw [←relativeCutORing_structure U ι hι ind oracle hU hA h0] at h
  exact h.trans (eval_guardMergeFormula meet sig c o v w e f g r p q)

noncomputable def mergePhaseIndFormula (meet sig : Bool) : Semisentence K 5 :=
  let read := runReadoutFormula U ι oracle sig
  let l : Semisentence K 15 := read/[#10,#11,#12,#13,#7,#4,#1]
  let r : Semisentence K 15 := read/[#10,#11,#12,#13,#6,#3,#0]
  let out : Semisentence K 15 := read/[#10,#11,#12,#13,#8,#5,#2]
  let body := out 🡘 (if meet then l ⋏ r else l ⋎ r)
  allRep U ι oracle (allRep U ι oracle (allRep U ι oracle (allRep U ι oracle (allRep U ι oracle
    (allRep U ι oracle (allRep U ι oracle (allRep U ι oracle (allRep U ι oracle (allRep U ι oracle
      ((pointReadoutFormula U ι oracle)/[#9,#10] 🡒
        (codeReadoutTen U ι oracle)/[#14,#9,#8,#7,#6,#5,#4,#3,#2,#1,#0] 🡒 body))))))))))

include hι ind in
omit [𝗘𝗤 CutLanguage.L ⪯ U] in
theorem eval_mergePhaseIndFormula (meet sig : Bool) (a b s t z : M) :
    (mergePhaseIndFormula U ι oracle meet sig).Evalb ![a,b,s,t,z] ↔
      ∀ c o v w e f g r p q : D,
        (pointReadoutFormula U ι oracle).Eval ![c.val,a] Empty.elim →
        (codeReadoutTen U ι oracle).Eval
          ![z,c.val,o.val,v.val,w.val,e.val,f.val,g.val,r.val,p.val,q.val] Empty.elim →
        (S (runProject sig (makeReader b s t a)) 3 (packNames 3 ![o.val,e.val,r.val]) ↔
          TruthOp meet
            (S (runProject sig (makeReader b s t a)) 3 (packNames 3 ![v.val,f.val,p.val]))
            (S (runProject sig (makeReader b s t a)) 3 (packNames 3 ![w.val,g.val,q.val]))) := by
  cases meet <;>
    simp [mergePhaseIndFormula,TruthOp,Semiformula.Evalb,eval_allRep U ι hι ind oracle,
      Semiformula.eval_substs,Matrix.comp_vecCons'',eval_runReadoutFormula U ι hι ind oracle]

include ax hDiag in
theorem eval_actual_mergePhaseIndFormula (meet sig : Bool) (a : M) :
    (mergePhaseIndFormula U ι oracle meet sig).Evalb
      ![a,⌜baseReader⌝,⌜sigmaGuard⌝,⌜piGuardNeg⌝,⌜guardMergeFormula meet sig⌝] ↔
        if sig then SM meet a else PM meet a := by
  letI := Ar
  letI := Pm
  rw [eval_mergePhaseIndFormula U ι hι ind oracle]
  simp only [pointReadoutFormula_iff U ι hι ind oracle hU hA h0,
    codeReadoutTen_guard U ax ι hι ind oracle hU hA h0 hDiag]
  cases sig
  · change (∀ c o v w e f g r p q : D, c = point a → o = tags (schedule v w) ∧
      PhaseAdmitted 1 c v ∧ PhaseAdmitted 1 c w ∧ MatrixMergeAgree meet v w e f g r p q →
      (Pr a o e r ↔ TruthOp meet (Pr a v f p) (Pr a w g q))) ↔ PM meet a
    constructor
    · intro h v w e f g r p q hV hW hG
      exact h (point a) (tags (schedule v w)) v w e f g r p q rfl ⟨rfl,hV,hW,hG⟩
    · rintro h c o v w e f g r p q rfl ⟨rfl,hV,hW,hG⟩
      exact h v w e f g r p q hV hW hG
  · change (∀ c o v w e f g r p q : D, c = point a → o = tags (schedule v w) ∧
      PhaseAdmitted 0 c v ∧ PhaseAdmitted 0 c w ∧ MatrixMergeAgree meet v w e f g r p q →
      (Sr a o e r ↔ TruthOp meet (Sr a v f p) (Sr a w g q))) ↔ SM meet a
    constructor
    · intro h v w e f g r p q hV hW hG
      exact h (point a) (tags (schedule v w)) v w e f g r p q rfl ⟨rfl,hV,hW,hG⟩
    · rintro h c o v w e f g r p q rfl ⟨rfl,hV,hW,hG⟩
      exact h v w e f g r p q hV hW hG

noncomputable def mergeIndFormula (meet : Bool) : Semisentence K 6 :=
  (mergePhaseIndFormula U ι oracle meet true)/[#0,#1,#2,#3,#4] ⋏
    (mergePhaseIndFormula U ι oracle meet false)/[#0,#1,#2,#3,#5]

theorem run_merge_internal (meet : Bool) (a : M) : SM meet a ∧ PM meet a := by
  let V : Fin 5 → M := ![⌜baseReader⌝,⌜sigmaGuard⌝,⌜piGuardNeg⌝,
    ⌜guardMergeFormula meet true⌝,⌜guardMergeFormula meet false⌝]
  let F := mergeIndFormula U ι oracle meet
  have h (i : M) : F.Evalb (i :> V) ↔ SM meet i ∧ PM meet i := by
    change (mergeIndFormula U ι oracle meet).Evalb
      ![i,⌜baseReader⌝,⌜sigmaGuard⌝,⌜piGuardNeg⌝,⌜guardMergeFormula meet true⌝,
        ⌜guardMergeFormula meet false⌝] ↔ _
    simp [mergeIndFormula,Semiformula.eval_substs,Semiformula.Evalb,
      eval_actual_mergePhaseIndFormula U ax ι hι ind oracle hU hA h0 hDiag,Matrix.comp_vecCons'']
  apply (h a).mp
  apply expandedInduct_params ind F V ?_ ?_ a
  · exact (h 0).mpr (merge_zero U ax ι hι ind oracle hU hA h0 hDiag meet)
  · intro i hi
    obtain ⟨hS,hP⟩ := (h i).mp hi
    exact (h (i+1)).mpr ⟨sigmaMerge_succ U ax ι hι ind oracle hU hA h0 hDiag meet i hP,
      piMerge_succ U ax ι hι ind oracle hU hA h0 hDiag meet i hS⟩

end TruthLib.RigidityArithmeticUpper.SatBlock
