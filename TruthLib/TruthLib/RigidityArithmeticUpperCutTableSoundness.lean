import TruthLib.RigidityArithmeticUpperCutTableProof
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

variable (U : Theory L) [U.Δ₁] [𝗘𝗤 L ⪯ U]
variable (ax : ∀ p : M, p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class → p ∈ U.Δ₁Class)
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hU : ∀ q ∈ U.Δ₁Class (V := M), L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → L.IsSentence q)
variable (h0 : RelativeConsistent (M := M) U (fun p : M => oracle.Evalb ![p]))
local notation "Hh" => RelativeHenkinSet U ι hι ind oracle
local notation "Dh" => RelativeDomain U ι hι ind oracle

open SatBlock
local notation "Sh" => RelativeHenkinSatisfies U ι hι ind oracle

local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "vv" => cutInterpTermValue U ax ι hι ind oracle hU hA h0

include ax hU hA h0 in
omit [𝗘𝗤 L ⪯ U] in
theorem cutProof_PA_readout {s q : M} (hq : IsFormula ℒₒᵣ q)
    (hs : ∀ z ∈ s, Hh (neg ℒₒᵣ z)) (hd : Derivable (𝗣𝗔 : ArithmeticTheory) (insert q s)) :
    Hh q := by
  have hs' := (IsFormulaSet.insert_iff.mp hd.isFormulaSet).2
  obtain ⟨d,he,hD⟩ := hd
  apply relativeHenkinSet_of_derivable U ι hι ind oracle hU hA h0 (old_formula hq).1
    (s := s)
  · intro z hz
    rw [old_formula_neg (hs' _ hz)]
    exact hs z hz
  · exact relativeDerivable_of_native U ⟨d,he,old_derivation 𝗣𝗔 U ax hD⟩

include ax hU hA h0 in
omit [𝗘𝗤 L ⪯ U] in
theorem cutProof_PA_iff {p q : M} (hp : IsFormula ℒₒᵣ p) (hq : IsFormula ℒₒᵣ q)
    (he : Hh (iff ℒₒᵣ p q)) : Hh p ↔ Hh q := by
  let P : Formula M ℒₒᵣ := ⟨p,hp⟩
  let Q : Formula M ℒₒᵣ := ⟨q,hq⟩
  change Hh (P 🡘 Q).val at he
  change Hh P.val ↔ Hh Q.val
  constructor
  · intro h
    apply relative_old_mp U ι hι ind oracle hU hA h0 h
    exact relative_old_mp U ι hι ind oracle hU hA h0 he
      (relative_accepts_PA U ax ι hι ind oracle hU hA h0 (by cl_prover))
  · intro h
    apply relative_old_mp U ι hι ind oracle hU hA h0 h
    exact relative_old_mp U ι hι ind oracle hU hA h0 he
      (relative_accepts_PA U ax ι hι ind oracle hU hA h0 (by cl_prover))

include ax hU hA h0 in
/-- One-step substitution by any internal term, including open parameter
names. Its semantic value is the actual unique relative representative. -/
theorem cutProof_substitute (a : M) (t : Term M L) {p : M} (hp : IsSemiformula L 1 p) :
    Hh (cutTableTranslate a (substs1 L t.val p)) ↔
      Hh (cutTableTranslate a (substs1 L (^&(vv a t).val) p)) := by
  let x := (vv a t).val
  have ht := t.isSemiterm
  have ht' : IsFormula ℒₒᵣ (cutTableTranslate a (substs1 L t.val p)) :=
    cutInterpretationTable_translate_typed a (IsSemiformula.substs1 ht hp)
  have hx' : IsFormula ℒₒᵣ (cutTableTranslate a (substs1 L (^&x) p)) :=
    cutInterpretationTable_translate_typed a (IsSemiformula.substs1 (by simp) hp)
  apply cutProof_PA_iff U ax ι hι ind oracle hU hA h0 ht' hx'
  have hd := derivable_translateSubstEquiv (S := (𝗣𝗔 : ArithmeticTheory)) (b := x)
    (fun _ h => TruthLib.PAAxiomValidity.pa_axiom_sentence h)
    (cutInterpretationTable_sound 𝗣𝗔 a) symbolsStandard ht hp
  apply cutProof_PA_readout U ax ι hι ind oracle hU hA h0
    (IsSemiformula.iff.mpr ⟨ht',hx'⟩) _ hd
  have hdv (i : M) : Hh (neg ℒₒᵣ (neg ℒₒᵣ
      (substs1 ℒₒᵣ (^&i) (cutInterpretationTable a).[0]))) := by
    rw [cutInterpretationTable_domain]
    change Hh (neg ℒₒᵣ (neg ℒₒᵣ (substs1 ℒₒᵣ (^&i) (^⊤ : M))))
    simpa [substs1] using relative_accepts_PA U ax ι hι ind oracle hU hA h0
      (p := (⊤ : Formula M ℒₒᵣ)) (by simp)
  intro z hz
  rcases mem_bitInsert_iff.mp hz with rfl | hz
  · exact hdv x
  rcases mem_bitInsert_iff.mp hz with rfl | hz
  · have hg : IsSemiformula ℒₒᵣ 1 (varEqual ℒₒᵣ L (cutInterpretationTable a) t.val) := by
      simpa using IsSemiformula.varEqual (cutInterpretationTable_typed a) ht
    have he : IsFormula ℒₒᵣ (substs1 ℒₒᵣ (^&x) (varEqual ℒₒᵣ L (cutInterpretationTable a) t.val)) :=
      IsSemiformula.substs1 (by simp) hg
    rw [IsUFormula.neg_neg he.isUFormula]
    have hh := (cutInterpTermValue_iff U ax ι hι ind oracle hU hA h0 a t (vv a t)).mpr rfl
    rw [Semiformula.val_subst_fvar] at hh
    exact hh
  obtain ⟨i,_,rfl⟩ := mem_negDomSet_iff.mp hz
  exact hdv i

include ax hU hA h0 in
omit [𝗘𝗤 L ⪯ U] in
/-- Entire source-coded proof, not just a standard tree of inferences.
The only mixed assumptions required here are the two sets of axiom
values; none are proof rules or truth-induction hypotheses. -/
theorem cutProof_finite_sound (a : M) (T : Theory L) [T.Δ₁] {f q : M}
    (hax : ∀ p : M, p ∈ T.Δ₁Class ∨ p ∈ f → L.IsSentence p ∧ Hh (cutTableTranslate a p))
    (hq : IsFormula L q)
    (hd : RelativeProvable T (fun p => p ∈ f) q) : Hh (cutTableTranslate a q) := by
  obtain ⟨d,he,hD⟩ := hd
  obtain ⟨g,hg,hgD⟩ := cutProof_finite_rebase T hD
  have hs := cutProof_discharge (fun p hp => (hax p (hg p hp)).1) hgD
  rw [he] at hs
  have hh : Derivable (∅ : Theory L) (insert q (negatives (L := L) g)) :=
    hs.ofSetEq (fun x => by simp)
  have h := cutProof_translate a hh
  rw [translateSet_insert] at h
  apply cutProof_PA_readout U ax ι hι ind oracle hU hA h0
    (cutInterpretationTable_translate_typed a hq) _ h
  intro z hz
  obtain ⟨r,hr,rfl⟩ := mem_translateSet_iff.mp hz
  obtain ⟨p,hp,rfl⟩ := mem_negatives.mp hr
  have hx := hax p (hg p hp)
  rw [translate_neg (cutInterpretationTable_typed a) hx.1.1,
    IsUFormula.neg_neg (cutInterpretationTable_translate_typed a hx.1.1).isUFormula]
  exact hx.2

include ax hU hA h0 in
omit [𝗘𝗤 L ⪯ U] in
theorem cutProof_finite_consistent (a : M) (T : Theory L) [T.Δ₁] {f : M}
    (hax : ∀ p : M, p ∈ T.Δ₁Class ∨ p ∈ f → L.IsSentence p ∧ Hh (cutTableTranslate a p)) :
    RelativeConsistent T (fun p => p ∈ f) := by
  intro h
  have hh := cutProof_finite_sound U ax ι hι ind oracle hU hA h0 a T hax (by simp) h
  apply cutTable_readout_falsum U ι hι ind oracle hU hA h0 a 0 0
  unfold cutTableTranslate
  rw [relativeHenkinSatisfies_zero_iff U ι hι ind oracle
    (old_semiformula (cutInterpretationTable_translate_typed a (by simp : IsFormula L (^⊥ : M))))]
  exact hh

end TruthLib.RigidityArithmeticUpper.CutLanguage
