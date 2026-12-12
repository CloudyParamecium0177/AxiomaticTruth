import TruthLib.RigidityArithmeticUpperSatUniversal

/-! Reifying the target numeral point of a source-internal reader
index, so source induction can refer to the exact target cutoff. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def pointSentenceGraph : ArithmeticSemisentence 3 :=
  “c x a. ∃ t u, !qqFvarDef t x ∧ !numeralGraph u a ∧ !qqEQDef c t u”

theorem pointSentenceGraph_iff (c x a : M) :
    pointSentenceGraph.Eval ![c,x,a] Empty.elim ↔
      c = (Bootstrapping.Semiformula.equal (Bootstrapping.Semiterm.fvar x) (cutNumeral a) :
        Formula M CutLanguage.L).val := by
  simp [pointSentenceGraph,cutNumeral,Bootstrapping.Semiformula.equal,quote_rel_def]
  rfl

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
local notation "N" => relativeModelStructure U ι hι ind oracle hU hA h0
local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0
set_option linter.style.haveILetI false

noncomputable def pointReadoutFormula : Semisentence K 2 :=
  ∃¹ ((Semiformula.lMap ι pointSentenceGraph) ⋏ (relativeHenkinSetFormula U ι oracle)/[#0])

include hι ind in
theorem pointReadoutFormula_iff (x : D) (a : M) :
    (pointReadoutFormula U ι oracle).Eval ![x.val,a] Empty.elim ↔ x = point a := by
  simp [pointReadoutFormula,Semiformula.eval_substs,eval_lift ι hι,pointSentenceGraph_iff,
    eval_relativeHenkinSetFormula U ι hι ind oracle,Matrix.comp_vecCons'']
  rw [←relativeTermValue_eq_iff U ι hι ind oracle hU hA h0,
    relativeTermValue_fvar U ι hι ind oracle hU hA h0,relativeCutPoint]

include ax hDiag in
theorem relativeCutPoint_zero :
    letI := Ar
    point (0:M) = (0:D) := by
  letI := Ar
  have h := (relative_cut_elementary_semantics U ax ι hι ind oracle hU hA h0 hDiag
    (“x. x = 0” : ArithmeticSemisentence 1) (![0] : Fin 1 → M)).mpr (by simp)
  rw [←relativeCutORing_structure U ι hι ind oracle hU hA h0] at h
  simpa [Matrix.comp_vecCons''] using h

end TruthLib.RigidityArithmeticUpper.SatBlock
