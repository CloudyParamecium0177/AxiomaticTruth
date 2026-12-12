import TruthLib.RigidityArithmeticUpperCutInternalTable
import TruthLib.RigidityArithmeticUpperSatInductionReindex

namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin SatBlock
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
local notation "N" => relativeModelStructure U ι hι ind oracle hU hA h0
local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "Pm" => relativeCutPA U ax ι hι ind oracle hU hA h0 hDiag
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0
local notation "Lc" => literalCutSat U ι hι ind oracle



omit [𝗘𝗤 L ⪯ U] in
theorem cutTable_sat_denotes (a : M) (p e : D) :
    S (tableRel (cutInterpretationTable a) 2 2) 2 (packNames 2 ![p.val,e.val]) ↔ Lc a p e := by
  rw [tableRel,cutInterpretationTable_sat]
  rfl

include ax hU hA h0 in
theorem cutTable_cutoff_denotes (a : M) (x : D) :
    S (tableFunc (cutInterpretationTable a) 0 2) 1 (packNames 1 ![x.val]) ↔ x = point a := by
  rw [tableFunc,cutInterpretationTable_cutoff]
  let Q : Bootstrapping.Semiformula M ℒₒᵣ 2 :=
    ⌜(“u v. v = u” : ArithmeticSemisentence 2)⌝
  have hc : Q.subst (Fin.cases (𝕹 a) (fun i : Fin 1 => Bootstrapping.Semiterm.bvar (id i))) =
      cutConstantGraph a := by
    simp [Q,cutConstantGraph]
    rfl
  rw [←hc]
  have h := relative_numeral_reindex U ax ι hι ind oracle hU hA h0 Q a
    (id : Fin 1 → Fin 1) (![x] : Fin 1 → D)
  have hv : (fun i => (![x] i).val) = ![x.val] := by
    funext i
    have e : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have ht : Fin.cases (point a).val (fun i : Fin 1 => (![x] (id i)).val) =
      ![(point a).val,x.val] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      have e : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
  rw [hv,ht] at h
  simp only [Nat.cast_one] at h
  rw [h]
  have hq := relative_packed_old_quote U ι hι ind oracle hU hA h0
    (“u v. v = u” : ArithmeticSemisentence 2) ![point a,x]
  have he : (fun i => (![point a,x] i).val) = ![(point a).val,x.val] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      have e : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
  rw [he] at hq
  rw [←relativeCutORing_structure U ι hι ind oracle hU hA h0] at hq
  change S Q.val 2 (packNames 2 ![(point a).val,x.val]) ↔ _ at hq
  exact hq

theorem cutTable_domainAt (a i : M) :
    domainAt ℒₒᵣ (cutInterpretationTable a) i = (^⊤ : M) := by
  rw [domainAt,tableDomain,cutInterpretationTable_domain]
  change subst ℒₒᵣ (^#i ∷ 0) (^⊤ : M) = ^⊤
  simp

theorem cutTable_translate_all_literal (a p : M) (hp : IsUFormula L p) :
    translate ℒₒᵣ L (cutInterpretationTable a) (^∀ p) =
      (^∀ imp ℒₒᵣ ^⊤ (translate ℒₒᵣ L (cutInterpretationTable a) p)) := by
  rw [translate_all hp,cutTable_domainAt]

theorem cutTable_translate_exs_literal (a p : M) (hp : IsUFormula L p) :
    translate ℒₒᵣ L (cutInterpretationTable a) (^∃ p) =
      (^∃ (^⊤ ^⋏ translate ℒₒᵣ L (cutInterpretationTable a) p)) := by
  rw [translate_exs hp,cutTable_domainAt]

noncomputable def cutTableTranslate (a p : M) : M := translate ℒₒᵣ L (cutInterpretationTable a) p
local notation "H" => RelativeHenkinSet U ι hι ind oracle

include hU hA h0 in
theorem cutTable_readout_all (a n p s : M) (hp : IsSemiformula L (n+1) p) :
    S (cutTableTranslate a (^∀ p)) n s ↔ ∀ x : D, S (cutTableTranslate a p) (n+1) (ppair x.val s) := by
  have ht := cutInterpretationTable_translate_typed a hp
  have hf := IsSemiformula.imp.mpr ⟨(by simp : IsSemiformula ℒₒᵣ (n+1) ^⊤),ht⟩
  unfold cutTableTranslate
  rw [cutTable_translate_all_literal a p hp.isUFormula,
    relative_satisfies_all_on_domain U ι hι ind oracle hU hA h0 symbolsStandard (old_semiformula hf)]
  apply forall_congr'
  intro x
  rw [relative_sat_old_imp U ι hι ind oracle hU hA h0 (by simp : IsSemiformula ℒₒᵣ (n+1) ^⊤) ht]
  have htop : S (^⊤ : M) (n+1) (ppair x.val s) := by
    unfold RelativeHenkinSatisfies
    rw [substs_verum]
    exact relativeHenkinSet_of_internal_proof U ι hι ind oracle hU hA h0
      (Entailment.verum : U.internalize M ⊢ (⊤ : Bootstrapping.Formula M L))
  simp [htop]

include hU hA h0 in
theorem cutTable_readout_exs (a n p s : M) (hp : IsSemiformula L (n+1) p) :
    S (cutTableTranslate a (^∃ p)) n s ↔ ∃ x : D, S (cutTableTranslate a p) (n+1) (ppair x.val s) := by
  have ht := cutInterpretationTable_translate_typed a hp
  have hf := IsSemiformula.and.mpr ⟨(by simp : IsSemiformula ℒₒᵣ (n+1) ^⊤),ht⟩
  unfold cutTableTranslate
  rw [cutTable_translate_exs_literal a p hp.isUFormula,
    relative_satisfies_exists_on_domain U ι hι ind oracle hU hA h0 symbolsStandard (old_semiformula hf)]
  apply exists_congr
  intro x
  rw [relativeHenkinSatisfies_and_iff U ι hι ind oracle hU hA h0
    (by simp : IsSemiformula L (n+1) ^⊤) (old_semiformula ht)]
  have htop : S (^⊤ : M) (n+1) (ppair x.val s) := by
    unfold RelativeHenkinSatisfies
    rw [substs_verum]
    exact relativeHenkinSet_of_internal_proof U ι hι ind oracle hU hA h0
      (Entailment.verum : U.internalize M ⊢ (⊤ : Bootstrapping.Formula M L))
  simp [htop]

include hU hA h0 in
omit [𝗘𝗤 L ⪯ U] in
theorem cutTable_readout_and (a n p q s : M)
    (hp : IsSemiformula L n p) (hq : IsSemiformula L n q) :
    S (cutTableTranslate a (p ^⋏ q)) n s ↔
      S (cutTableTranslate a p) n s ∧ S (cutTableTranslate a q) n s := by
  unfold cutTableTranslate
  rw [translate_and hp.isUFormula hq.isUFormula]
  exact relativeHenkinSatisfies_and_iff U ι hι ind oracle hU hA h0
    (old_semiformula (cutInterpretationTable_translate_typed a hp))
    (old_semiformula (cutInterpretationTable_translate_typed a hq)) s

include hU hA h0 in
omit [𝗘𝗤 L ⪯ U] in
theorem cutTable_readout_or (a n p q s : M)
    (hp : IsSemiformula L n p) (hq : IsSemiformula L n q) :
    S (cutTableTranslate a (p ^⋎ q)) n s ↔
      S (cutTableTranslate a p) n s ∨ S (cutTableTranslate a q) n s := by
  unfold cutTableTranslate
  rw [translate_or hp.isUFormula hq.isUFormula]
  exact relativeHenkinSatisfies_or_iff U ι hι ind oracle hU hA h0
    (old_semiformula (cutInterpretationTable_translate_typed a hp))
    (old_semiformula (cutInterpretationTable_translate_typed a hq)) s

include hU hA h0 in
omit [𝗘𝗤 L ⪯ U] in
theorem cutTable_readout_neg (a n p s : M) (hp : IsSemiformula L n p) :
    S (cutTableTranslate a (neg L p)) n s ↔ ¬ S (cutTableTranslate a p) n s := by
  have ht := cutInterpretationTable_translate_typed a hp
  unfold cutTableTranslate
  rw [translate_neg (cutInterpretationTable_typed a) hp,←old_formula_neg ht]
  exact relativeHenkinSatisfies_neg_iff U ι hι ind oracle hU hA h0 (old_semiformula ht) s

include hU hA h0 in
omit [𝗘𝗤 L ⪯ U] in
theorem cutTable_readout_verum (a n s : M) : S (cutTableTranslate a ^⊤) n s := by
  rw [cutTableTranslate,translate_verum]
  unfold RelativeHenkinSatisfies
  rw [substs_verum]
  exact relativeHenkinSet_of_internal_proof U ι hι ind oracle hU hA h0
    (Entailment.verum : U.internalize M ⊢ (⊤ : Bootstrapping.Formula M L))

include hU hA h0 in
omit [𝗘𝗤 L ⪯ U] in
theorem cutTable_readout_falsum (a n s : M) : ¬ S (cutTableTranslate a ^⊥) n s := by
  have h := relativeHenkinSatisfies_neg_iff U ι hι ind oracle hU hA h0
    (by simp : IsSemiformula L n ^⊤) s
  rw [cutTableTranslate,translate_falsum]
  have ht := cutTable_readout_verum U ι hι ind oracle hU hA h0 a n s
  rw [cutTableTranslate,translate_verum] at ht
  intro hf
  exact (h.mp (by simpa using hf)) ht

end TruthLib.RigidityArithmeticUpper.CutLanguage
