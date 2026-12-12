import TruthLib.RigidityArithmeticUpperSatTargetArithmetic

/-! Expanded-source definability of the literal Cut block reader: its
index is from the source, its three arguments are target elements
represented by natural names in the source. In particular the source's
full induction proves that no artificial truth restriction remains
when the complete target block prefix is already empty. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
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
local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "Pm" => relativeCutPA U ax ι hι ind oracle hU hA h0 hDiag
local notation "Sr" => sigmaRun U ι hι ind oracle
local notation "Pr" => piRun U ι hι ind oracle
set_option linter.style.haveILetI false

/-- Source expanded induction with actual free parameters. This is the
ordinary universal closure of the same induction schema, not induction
in an expansion of the target model. -/
theorem expandedInduct_params
    (ind : M↓[K] ⊧* InductionScheme K (fun _ => True)) {n : ℕ}
    (φ : Semisentence K (n+1)) (v : Fin n → M) :
    φ.Evalb (0 :> v) → (∀ i : M, φ.Evalb (i :> v) → φ.Evalb ((i+1) :> v)) →
      ∀ i : M, φ.Evalb (i :> v) := by
  let ω : Rew K Empty (n+1) ℕ 1 :=
    Rew.bind ((#0 : FirstOrder.Semiterm K ℕ 1) :> fun j : Fin n => &(j.val)) Empty.elim
  let ψ : Semiformula K ℕ 1 := ω ▹ φ
  let f : ℕ → M := fun i => if h : i < n then v ⟨i,h⟩ else 0
  have he (x : M) : ψ.Eval ![x] f ↔ φ.Evalb (x :> v) := by
    rw [Semiformula.eval_rew]
    have hb : FirstOrder.Semiterm.val ![x] f ∘ ω ∘ FirstOrder.Semiterm.bvar = x :> v := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => simp [ω,f,Function.comp_def,i.isLt]
    have hf : FirstOrder.Semiterm.val ![x] f ∘ ω ∘ FirstOrder.Semiterm.fvar = Empty.elim :=
      funext fun i => i.elim
    rw [hb,hf]
  have hax : (succInd ψ).univCl ∈ InductionScheme K (fun _ => True) := ⟨ψ,trivial,rfl⟩
  have h := models_theory_iff.mp ind _ hax
  have h' : ∀ f : ℕ → M, ψ.Eval ![0] f → (∀ x, ψ.Eval ![x] f → ψ.Eval ![x+1] f) →
      ∀ x, ψ.Eval ![x] f := by
    simpa [models_iff,Semiformula.eval_univCl,succInd,Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using h
  intro hb hs x
  exact (he x).mp <| h' f ((he 0).mpr hb) (fun i hi => (he (i+1)).mpr (hs i ((he i).mp hi))) x

noncomputable def runProject (sig : Bool) (y : M) : M := if sig then π₁ y else π₂ y

noncomputable def runCodeGraph (sig : Bool) : ArithmeticSemisentence 5 :=
  let proj : ArithmeticSemisentence 2 := if sig then pi₁Def.val else pi₂Def.val
  “q a b s t. ∃ y, !makeReaderGraph y b s t a ∧ !proj q y”

theorem eval_runCodeGraph (sig : Bool) (q a b s t : M) :
    (runCodeGraph sig).Eval ![q,a,b,s,t] Empty.elim ↔ q = runProject sig (makeReader b s t a) := by
  cases sig <;> simp [runCodeGraph,runProject,makeReaderGraph_iff,Matrix.comp_vecCons'']

noncomputable def packThreeReadout : ArithmeticSemisentence 5 :=
  “x n v e p. n = 3 ∧ ∃ y z, !ppairDef y p 0 ∧ !ppairDef z e y ∧ !ppairDef x v z”

theorem eval_packThreeReadout (x n v e p : M) :
    packThreeReadout.Eval ![x,n,v,e,p] Empty.elim ↔ n = 3 ∧ x = packNames 3 ![v,e,p] := by
  simp [packThreeReadout,packNames,Matrix.vecTail,Arithmetic.numeral_eq_natCast_app]

/-- Slots: source index, three source syntax-code parameters, three
source representatives of target elements. -/
noncomputable def runReadoutFormula (sig : Bool) : Semisentence K 7 :=
  let C := Semiformula.lMap ι (runCodeGraph sig)
  let P := Semiformula.lMap ι packThreeReadout
  ∃¹ ∃¹ ∃¹ (C/[#2,#3,#4,#5,#6] ⋏ P/[#1,#0,#7,#8,#9] ⋏
    (relativeHenkinSatisfiesFormula U ι oracle)/[#2,#0,#1])

include hι ind in
omit [𝗘𝗤 CutLanguage.L ⪯ U] in
theorem eval_runReadoutFormula (sig : Bool) (a b s t v e p : M) :
    (runReadoutFormula U ι oracle sig).Eval ![a,b,s,t,v,e,p] Empty.elim ↔
      S (runProject sig (makeReader b s t a)) 3 (packNames 3 ![v,e,p]) := by
  simp [runReadoutFormula,Semiformula.eval_substs,Semiformula.Evalb,eval_lift ι hι,
    eval_runCodeGraph,eval_packThreeReadout,eval_relativeHenkinSatisfiesFormula U ι hι ind oracle,Matrix.comp_vecCons'']

noncomputable def stableEmptyFormula : Semisentence K 7 :=
  let P := Semiformula.lMap ι packThreeReadout
  let B : Semisentence K 7 := ∃¹ ∃¹ (P/[#1,#0,#6,#7,#8] ⋏
    (relativeHenkinSatisfiesFormula U ι oracle)/[#3,#0,#1])
  ((runReadoutFormula U ι oracle true) 🡘 B) ⋏ ((runReadoutFormula U ι oracle false) 🡘 B)

include hι ind in
omit [𝗘𝗤 CutLanguage.L ⪯ U] in
theorem eval_stableEmptyFormula (a b s t v e p : M) :
    (stableEmptyFormula U ι oracle).Evalb ![a,b,s,t,v,e,p] ↔
      (S (runProject true (makeReader b s t a)) 3 (packNames 3 ![v,e,p]) ↔
        S b 3 (packNames 3 ![v,e,p])) ∧
      (S (runProject false (makeReader b s t a)) 3 (packNames 3 ![v,e,p]) ↔
        S b 3 (packNames 3 ![v,e,p])) := by
  simp [stableEmptyFormula,Semiformula.eval_substs,Semiformula.Evalb,eval_lift ι hι,
    eval_packThreeReadout,eval_relativeHenkinSatisfiesFormula U ι hι ind oracle,Matrix.comp_vecCons'']
  rw [eval_runReadoutFormula U ι hι ind oracle true,eval_runReadoutFormula U ι hι ind oracle false]

include ax hDiag in
theorem run_stable_empty (a : M) (e p : D) :
    letI := Ar
    letI := Pm
    (Sr a 0 e p ↔ BoundedSatisfied e p) ∧ (Pr a 0 e p ↔ BoundedSatisfied e p) := by
  letI := Ar
  letI := Pm
  let V : Fin 6 → M := ![⌜baseReader⌝,⌜sigmaGuard⌝,⌜piGuardNeg⌝,(0:D).val,e.val,p.val]
  let F := stableEmptyFormula U ι oracle
  have H (i : M) : F.Evalb (i :> V) ↔
      (Sr i 0 e p ↔ BoundedSatisfied e p) ∧ (Pr i 0 e p ↔ BoundedSatisfied e p) := by
    change (stableEmptyFormula U ι oracle).Evalb
      ![i,⌜baseReader⌝,⌜sigmaGuard⌝,⌜piGuardNeg⌝,(0:D).val,e.val,p.val] ↔ _
    rw [eval_stableEmptyFormula U ι hι ind oracle]
    have hs := sigmaRun_actual_zero U ax ι hι ind oracle hU hA h0 hDiag (0:D) e p
    unfold sigmaRun at hs
    rw [sigmaReader_zero, _root_.eq_self_iff_true, true_and] at hs
    rw [hs]
    rfl
  apply (H a).mp
  apply expandedInduct_params ind F V ?_ ?_ a
  · apply (H 0).mpr
    rw [sigmaRun_actual_zero U ax ι hι ind oracle hU hA h0 hDiag,
      piRun_actual_zero U ax ι hι ind oracle hU hA h0 hDiag]
    simp
  · intro i hi
    obtain ⟨hS,hP⟩ := (H i).mp hi
    apply (H (i+1)).mpr
    rw [sigmaRun_actual U ax ι hι ind oracle hU hA h0 hDiag,
      piRun_actual U ax ι hι ind oracle hU hA h0 hDiag]
    simp [hS,hP,len_zero_iff_eq_nil]

end TruthLib.RigidityArithmeticUpper.SatBlock
