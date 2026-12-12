import TruthLib.RigidityArithmeticUpperSatLocalCS

/-! Transport of the actual literal reader through pointwise equality
of bounded-matrix truth, even when both the prefix and the stage are
internal. Target tuples range over the actual quotient arithmetic. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def MatrixAgree (v e f p q : M) : Prop :=
  ∀ u : M, len u = len v → (BoundedSatisfied (append u e) p ↔ BoundedSatisfied (append u f) q)

noncomputable def matrixAgreeFormula : ArithmeticSemisentence 5 :=
  “v e f p q. ∀ u n g h, !lenDef n u ∧ !lenDef n v ∧
    !appendGraph g u e ∧ !appendGraph h u f →
      (!boundedSatisfied.sigma g p ↔ !boundedSatisfied.sigma h q)”

theorem eval_matrixAgreeFormula (v e f p q : M) :
    matrixAgreeFormula.Evalb ![v,e,f,p,q] ↔ MatrixAgree v e f p q := by
  have hb (e p : M) :
      boundedSatisfied.sigma.val.Eval ![e,p] Empty.elim ↔ BoundedSatisfied e p :=
    (BoundedSatisfied.defined (V := M)).iff_delta_sigma
  simp [matrixAgreeFormula,Matrix.comp_vecCons'',hb,appendGraph_iff,MatrixAgree]
  aesop

theorem matrixAgree_step {b v e f p q u : M} (h : MatrixAgree v e f p q)
    (hu : len u = run b v) : MatrixAgree (rest b v) (append u e) (append u f) p q := by
  intro t ht
  have hlen : len (append t u) = len v := by
    rw [append_len,ht,rest_len,hu]
    exact tsub_add_cancel_of_le (run_bound b v)
  simpa [append_assoc] using h (append t u) hlen

noncomputable def packFiveReadout : ArithmeticSemisentence 7 :=
  “x n v e f p q. n = 5 ∧ ∃ a b c d,
    !ppairDef a q 0 ∧ !ppairDef b p a ∧ !ppairDef c f b ∧ !ppairDef d e c ∧ !ppairDef x v d”

theorem eval_packFiveReadout (x n v e f p q : M) :
    packFiveReadout.Eval ![x,n,v,e,f,p,q] Empty.elim ↔ n = 5 ∧ x = packNames 5 ![v,e,f,p,q] := by
  simp [packFiveReadout,packNames,Matrix.vecTail,Arithmetic.numeral_eq_natCast_app]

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
local notation "Pr" => piRun U ι hι ind oracle

noncomputable def codeReadoutFive : Semisentence K 6 :=
  let X := Semiformula.lMap ι packFiveReadout
  ∃¹ ∃¹ (X/[#1,#0,#3,#4,#5,#6,#7] ⋏
    (relativeHenkinSatisfiesFormula U ι oracle)/[#2,#0,#1])

include hι ind in
omit [𝗘𝗤 CutLanguage.L ⪯ U] in
theorem eval_codeReadoutFive (c v e f p q : M) :
    (codeReadoutFive U ι oracle).Eval ![c,v,e,f,p,q] Empty.elim ↔
      S c 5 (packNames 5 ![v,e,f,p,q]) := by
  simp [codeReadoutFive, Semiformula.eval_substs,eval_lift ι hι, eval_packFiveReadout,
    eval_relativeHenkinSatisfiesFormula U ι hι ind oracle,Matrix.comp_vecCons'']

include ax hDiag in
theorem codeReadoutFive_matrixAgree (v e f p q : D) :
    letI := Ar
    letI := Pm
    (codeReadoutFive U ι oracle).Eval ![⌜matrixAgreeFormula⌝,v.val,e.val,f.val,p.val,q.val] Empty.elim
      ↔ MatrixAgree v e f p q := by
  letI := Ar
  letI := Pm
  rw [eval_codeReadoutFive U ι hι ind oracle]
  have h := relative_packed_old_quote U ι hι ind oracle hU hA h0 matrixAgreeFormula ![v,e,f,p,q]
  rw [←relativeCutORing_structure U ι hι ind oracle hU hA h0] at h
  exact h.trans (eval_matrixAgreeFormula v e f p q)

noncomputable def allRep {n : ℕ} (F : Semisentence K (n+1)) : Semisentence K n :=
  ∀¹ ((relativeRepresentativeFormula U ι oracle)/[#0] 🡒 F)

include hι ind in
omit [𝗘𝗤 CutLanguage.L ⪯ U] in
theorem eval_allRep {n : ℕ} (F : Semisentence K (n+1)) (a : Fin n → M) :
    (allRep U ι oracle F).Eval a Empty.elim ↔
      ∀ x : D, F.Eval (x.val :> a) Empty.elim := by
  simp [allRep,Semiformula.eval_substs,eval_relativeRepresentativeFormula U ι hι ind oracle]

/-- The outer parameters are a, base code, σ guard code, π guard code,
and a code for the standard target arithmetic agreement formula. -/
noncomputable def matTransportFormula : Semisentence K 5 :=
  let leftRun := runReadoutFormula U ι oracle true
  let rightRun := runReadoutFormula U ι oracle false
  allRep U ι oracle (allRep U ι oracle (allRep U ι oracle
    (allRep U ι oracle (allRep U ι oracle
      ((codeReadoutFive U ι oracle)/[#9,#4,#3,#2,#1,#0] 🡒
        ((leftRun/[#5,#6,#7,#8,#4,#3,#1] 🡘 leftRun/[#5,#6,#7,#8,#4,#2,#0]) ⋏
        (rightRun/[#5,#6,#7,#8,#4,#3,#1] 🡘 rightRun/[#5,#6,#7,#8,#4,#2,#0])))))))

include hι ind in
omit [𝗘𝗤 CutLanguage.L ⪯ U] in
theorem eval_matTransportFormula (a b s t c : M) :
    (matTransportFormula U ι oracle).Evalb ![a,b,s,t,c] ↔
      ∀ v e f p q : D,
        (codeReadoutFive U ι oracle).Eval ![c,v.val,e.val,f.val,p.val,q.val] Empty.elim →
        (S (runProject true (makeReader b s t a)) 3 (packNames 3 ![v.val,e.val,p.val]) ↔
          S (runProject true (makeReader b s t a)) 3 (packNames 3 ![v.val,f.val,q.val])) ∧
        (S (runProject false (makeReader b s t a)) 3 (packNames 3 ![v.val,e.val,p.val]) ↔
          S (runProject false (makeReader b s t a)) 3 (packNames 3 ![v.val,f.val,q.val])) := by
  simp only [matTransportFormula,Semiformula.Evalb,eval_allRep U ι hι ind oracle]
  apply forall_congr'; intro v
  apply forall_congr'; intro e
  apply forall_congr'; intro f
  apply forall_congr'; intro p
  apply forall_congr'; intro q
  simp [Semiformula.eval_substs,eval_runReadoutFormula U ι hι ind oracle,Matrix.comp_vecCons'']

include ax hDiag in
theorem run_transport_matrix (a : M) :
    letI := Ar
    letI := Pm
    ∀ v e f p q : D, MatrixAgree v e f p q →
      (Sr a v e p ↔ Sr a v f q) ∧ (Pr a v e p ↔ Pr a v f q) := by
  letI := Ar
  letI := Pm
  let V : Fin 4 → M := ![⌜baseReader⌝,⌜sigmaGuard⌝,⌜piGuardNeg⌝,⌜matrixAgreeFormula⌝]
  let F := matTransportFormula U ι oracle
  have H (i : M) : F.Evalb (i :> V) ↔
      ∀ v e f p q : D, MatrixAgree v e f p q →
        (Sr i v e p ↔ Sr i v f q) ∧ (Pr i v e p ↔ Pr i v f q) := by
    change (matTransportFormula U ι oracle).Evalb
      ![i,⌜baseReader⌝,⌜sigmaGuard⌝,⌜piGuardNeg⌝,⌜matrixAgreeFormula⌝] ↔ _
    rw [eval_matTransportFormula U ι hι ind oracle]
    change (∀ v e f p q : D, _ → (Sr i v e p ↔ Sr i v f q) ∧ (Pr i v e p ↔ Pr i v f q)) ↔ _
    simp only [codeReadoutFive_matrixAgree U ax ι hι ind oracle hU hA h0 hDiag]
  apply (H a).mp
  apply expandedInduct_params ind F V ?_ ?_ a
  · apply (H 0).mpr
    intro v e f p q h
    simp only [sigmaRun_actual_zero U ax ι hι ind oracle hU hA h0 hDiag,
      piRun_actual_zero U ax ι hι ind oracle hU hA h0 hDiag]
    have he : (v = 0 ∧ BoundedSatisfied e p) ↔ (v = 0 ∧ BoundedSatisfied f q) := by
      refine and_congr_right ?_
      intro hv
      simpa [hv] using h 0 (by simp [hv])
    exact ⟨he,he⟩
  · intro i hi
    have hi := (H i).mp hi
    apply (H (i+1)).mpr
    intro v e f p q h
    constructor
    · simp only [sigmaRun_actual U ax ι hι ind oracle hU hA h0 hDiag]
      apply exists_congr; intro u
      apply and_congr_right; intro hu
      exact (hi _ _ _ _ _ (matrixAgree_step h hu)).2
    · simp only [piRun_actual U ax ι hι ind oracle hU hA h0 hDiag]
      apply forall_congr'; intro u
      apply imp_congr_right; intro hu
      exact (hi _ _ _ _ _ (matrixAgree_step h hu)).1

end TruthLib.RigidityArithmeticUpper.SatBlock
