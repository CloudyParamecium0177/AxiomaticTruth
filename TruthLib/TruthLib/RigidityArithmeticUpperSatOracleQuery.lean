import TruthLib.RigidityArithmeticUpperSatLiteralTruthTable

namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def sourceSatQuery (a p e : M) : M :=
  ((satSemiformula a).subst (![𝕹 p,𝕹 e] : Bootstrapping.SemitermVec M ℒₒᵣ 2 0)).val

theorem sourceSatQuery_closed (a p e : M) : (ℒₒᵣ).IsSentence (sourceSatQuery a p e) := by
  let w : Bootstrapping.SemitermVec M ℒₒᵣ 2 0 := ![𝕹 p,𝕹 e]
  have hsat : (ℒₒᵣ).IsSemisentence ((2:ℕ):M) (satSemiformula a).val := by
    simpa only [satSemiformula_val,Nat.cast_ofNat] using satCode_closed a
  have h : ∀ j, (w j).shift = w j := by
    intro j
    cases j using Fin.cases
    · ext; simp [w,Bootstrapping.Semiterm.shift,numeral_shift]
    case succ i =>
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      ext; simp [w,Bootstrapping.Semiterm.shift,numeral_shift]
  simpa only [Nat.cast_zero,sourceSatQuery,w] using subst_no_free_names (satSemiformula a) hsat w h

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


local notation "S" => RelativeHenkinSatisfies U ι hι ind oracle
local notation "H" => RelativeHenkinSet U ι hι ind oracle
local notation "Lc" => literalCutSat U ι hι ind oracle

include ax hU hA h0 in
theorem sat_source_query_exact (a p e : M) :
    Lc a (point p) (point e) ↔ H (sourceSatQuery a p e) := by
  refine (relative_packed_native U ι hι ind oracle (satSemiformula a) ![(point p).val,(point e).val]).trans ?_
  let w : Bootstrapping.SemitermVec M ℒₒᵣ 2 0 :=
    ![Bootstrapping.Semiterm.fvar (point p).val,Bootstrapping.Semiterm.fvar (point e).val]
  let z : Bootstrapping.SemitermVec M ℒₒᵣ 2 0 := ![𝕹 p,𝕹 e]
  have hw : (fun i : Fin 2 => Bootstrapping.Semiterm.fvar (![ (point p).val,(point e).val] i)) = w := by
    apply funext; simp [w,Fin.forall_fin_succ]
  rw [hw]
  change H ((satSemiformula a).subst w).val ↔ H ((satSemiformula a).subst z).val
  apply relative_old_subst_congr U ax ι hι ind oracle hU hA h0
  have he (x : M) : H ((𝕹 x : Term M ℒₒᵣ) ≐ Bootstrapping.Semiterm.fvar (point x).val).val := by
    have h := relativeTermValue_spec U ι hι ind oracle hU hA h0 (cutNumeral x)
    have eq : ((𝕹 x : Term M ℒₒᵣ) ≐ Bootstrapping.Semiterm.fvar (point x).val).val =
      (Bootstrapping.Semiformula.equal (cutNumeral x)
        (Bootstrapping.Semiterm.fvar (point x).val)).val := by
      simp [Bootstrapping.Semiformula.equal,quote_rel_def,cutNumeral]
      rfl
    rwa [eq]
  intro i
  have he' (x : M) : H ((Bootstrapping.Semiterm.fvar (point x).val : Term M ℒₒᵣ) ≐ 𝕹 x).val := by
    exact relative_old_mp U ι hι ind oracle hU hA h0 (he x)
      (relative_accepts_PA U ax ι hι ind oracle hU hA h0
        (tprovable_equal_symm_imp (𝗣𝗔 : ArithmeticTheory) _ _))
  cases i using Fin.cases
  · exact he' p
  case succ i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact he' e

include ax hU hA h0 in
theorem sat_source_query_accepted (a p e : M)
    (h : oracle.Evalb ![sourceSatQuery a p e]) :
    Lc a (point p) (point e) :=
  (sat_source_query_exact U ax ι hι ind oracle hU hA h0 a p e).mpr
    (relativeHenkinSet_oracle_axiom U ι hι ind oracle hU hA h0 h)

include ax hU hA h0 in
theorem sat_source_query_rejected (a p e : M)
    (h : oracle.Evalb ![neg ℒₒᵣ (sourceSatQuery a p e)]) :
    ¬ Lc a (point p) (point e) := by
  have q := (sourceSatQuery_closed a p e).isSemiformula
  have ha := relativeHenkinSet_oracle_axiom U ι hι ind oracle hU hA h0 h
  rw [←old_formula_neg q,relativeHenkinSet_neg_iff U ι hι ind oracle hU hA h0 (old_semiformula q)] at ha
  exact fun hs => ha ((sat_source_query_exact U ax ι hι ind oracle hU hA h0 a p e).mp hs)

include ax hU hA h0 in
/-- The two literal PA sequents are exactly sufficient to turn agreement
of the prior signed arithmetic diagram into agreement of the new Sat
reader. The sequents are not hypotheses on the target truth values. -/
theorem sat_source_query_of_old_diagram (a p : M) (hp : (ℒₒᵣ).IsSentence p)
    (scope : M → Prop) (old : M → M → Prop)
    (ha : ∀ q, oldDiagram (L:=ℒₒᵣ) scope old q → oracle.Evalb ![q])
    (hs : scope p) (hsn : scope (neg ℒₒᵣ p))
    (hn : old (neg ℒₒᵣ p) 0 ↔ ¬old p 0)
    (forward : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      (⟨p,hp.isSemiformula⟩ : Bootstrapping.Formula M ℒₒᵣ) 🡒
      ⟨sourceSatQuery a p 0,(sourceSatQuery_closed a p 0).isSemiformula⟩)
    (backward : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      (⟨sourceSatQuery a p 0,(sourceSatQuery_closed a p 0).isSemiformula⟩ : Bootstrapping.Formula M ℒₒᵣ) 🡒
      ⟨p,hp.isSemiformula⟩) :
    Lc a (point p) (point (0:M)) ↔ old p 0 := by
  let P : Bootstrapping.Formula M ℒₒᵣ := ⟨p,hp.isSemiformula⟩
  let Q : Bootstrapping.Formula M ℒₒᵣ := ⟨sourceSatQuery a p 0,(sourceSatQuery_closed a p 0).isSemiformula⟩
  have hf : H (P 🡒 Q).val := relative_accepts_PA U ax ι hι ind oracle hU hA h0
    forward
  have hb : H (Q 🡒 P).val := relative_accepts_PA U ax ι hι ind oracle hU hA h0
    backward
  rw [sat_source_query_exact U ax ι hι ind oracle hU hA h0]
  constructor
  · intro hq
    by_contra hh
    have hn' : (ℒₒᵣ).IsSentence (neg ℒₒᵣ p) := Language.IsSemisentence.neg_iff.mpr hp
    have ha' := relativeHenkinSet_oracle_axiom U ι hι ind oracle hU hA h0
      (ha _ ⟨hn',hsn,hn.mpr hh⟩)
    rw [←old_formula_neg hp.isSemiformula,
      relativeHenkinSet_neg_iff U ι hι ind oracle hU hA h0 (old_semiformula hp.isSemiformula)] at ha'
    exact ha' (relative_old_mp U ι hι ind oracle hU hA h0 hq hb)
  · intro hh
    exact relative_old_mp U ι hι ind oracle hU hA h0
      (relativeHenkinSet_oracle_axiom U ι hι ind oracle hU hA h0 (ha _ ⟨hp,hs,hh⟩)) hf

#print axioms sourceSatQuery_closed
#print axioms sat_source_query_exact
#print axioms sat_source_query_accepted
#print axioms sat_source_query_rejected
#print axioms sat_source_query_of_old_diagram
end TruthLib.RigidityArithmeticUpper.SatBlock
