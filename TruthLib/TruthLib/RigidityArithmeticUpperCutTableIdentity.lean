import TruthLib.RigidityArithmeticUpperCutTableSoundness
import AlphaCentauri.Bootstrapping.Interpretability.Identity
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The same table, ignoring the genuinely new rows, is an identity
table on arithmetic; the new rows may contain nonstandard formulae. -/
theorem cutTable_identity (a : M) :
    IsTableOf (DirectTranslation.id (𝗣𝗔 : ArithmeticTheory)) (cutInterpretationTable a) where
  domain := by rw [tableDomain,cutInterpretationTable_domain]; rfl
  rel R := by
    cases R
    · change (cutInterpretationTable a).[1].[⟪(2:M),((0:ℕ):M)⟫] = _
      rw [Nat.cast_zero]
      exact cutInterpretationTable_eq a
    · change (cutInterpretationTable a).[1].[⟪(2:M),((1:ℕ):M)⟫] = _
      rw [Nat.cast_one]
      exact cutInterpretationTable_lt a
  func F := by
    cases F
    · change (cutInterpretationTable a).[2].[⟪(0:M),((0:ℕ):M)⟫] = _
      rw [Nat.cast_zero]
      exact cutInterpretationTable_zero a
    · change (cutInterpretationTable a).[2].[⟪(0:M),((1:ℕ):M)⟫] = _
      rw [Nat.cast_one]
      exact cutInterpretationTable_one a
    · change (cutInterpretationTable a).[2].[⟪(2:M),((0:ℕ):M)⟫] = _
      rw [Nat.cast_zero]
      exact cutInterpretationTable_add a
    · change (cutInterpretationTable a).[2].[⟪(2:M),((1:ℕ):M)⟫] = _
      rw [Nat.cast_one]
      exact cutInterpretationTable_mul a

private theorem cutTable_old_vectors (b : M) {n k v : M} (hv : IsSemitermVec ℒₒᵣ k n v)
    (ih : ∀ i < k, varEqual ℒₒᵣ L b v.[i] = varEqual ℒₒᵣ ℒₒᵣ b v.[i]) :
    IsUTermVec L k v ∧ varEqualVec ℒₒᵣ L b k v = varEqualVec ℒₒᵣ ℒₒᵣ b k v := by
  have h : IsSemitermVec L k n v :=
    IsSemitermVec.iff.mpr ⟨hv.lh,fun i hi => (old_term (hv.nth hi)).1⟩
  refine ⟨h.isUTerm,nth_ext' k (by rw [len_varEqualVec h.isUTerm])
    (by rw [len_varEqualVec hv.isUTerm]) ?_⟩
  intro i hi
  rw [nth_varEqualVec h.isUTerm hi,nth_varEqualVec hv.isUTerm hi,ih i hi]

theorem cutTable_old_term (b : M) {n t : M} (ht : IsSemiterm ℒₒᵣ n t) :
    varEqual ℒₒᵣ L b t = varEqual ℒₒᵣ ℒₒᵣ b t := by
  apply IsSemiterm.sigma1_induction (L := ℒₒᵣ)
    (P := fun t => varEqual ℒₒᵣ L b t = varEqual ℒₒᵣ ℒₒᵣ b t)
    (by definability) ?_ ?_ ?_ _ ht
  · simp
  · simp
  · intro k f v hf hv ih
    have hf' : L.IsFunc k f := by
      simp [Language.IsFunc,Language.isFunc,Language.LORDefinable.func] at hf ⊢
      tauto
    have h := cutTable_old_vectors b hv ih
    rw [varEqual_func hf' h.1,varEqual_func hf hv.isUTerm,h.2]

theorem cutTable_old_formula (b : M) {n p : M} (hp : IsSemiformula ℒₒᵣ n p) :
    translate ℒₒᵣ L b p = translate ℒₒᵣ ℒₒᵣ b p := by
  have hr' {k r : M} (hr : (ℒₒᵣ).IsRel k r) : L.IsRel k r := by
    simp [Language.IsRel,Language.isRel,Language.LORDefinable.rel] at hr ⊢
    tauto
  apply IsSemiformula.sigma1_structural_induction (L := ℒₒᵣ)
    (P := fun _ p => translate ℒₒᵣ L b p = translate ℒₒᵣ ℒₒᵣ b p)
    (by definability) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n k r v hr hv
    have h := cutTable_old_vectors b hv (fun i hi => cutTable_old_term b (hv.nth hi))
    rw [translate_rel (hr' hr) h.1,translate_rel hr hv.isUTerm,translateRel,translateRel,h.2]
  · intro n k r v hr hv
    have h := cutTable_old_vectors b hv (fun i hi => cutTable_old_term b (hv.nth hi))
    rw [translate_nrel (hr' hr) h.1,translate_nrel hr hv.isUTerm,translateRel,translateRel,h.2]
  · simp
  · simp
  · intro n p q hp hq ih iq
    rw [translate_and (old_formula hp).1.isUFormula (old_formula hq).1.isUFormula,
      translate_and hp.isUFormula hq.isUFormula,ih,iq]
  · intro n p q hp hq ih iq
    rw [translate_or (old_formula hp).1.isUFormula (old_formula hq).1.isUFormula,
      translate_or hp.isUFormula hq.isUFormula,ih,iq]
  · intro n p hp ih
    rw [translate_all (old_formula hp).1.isUFormula,translate_all hp.isUFormula,ih]
  · intro n p hp ih
    rw [translate_exs (old_formula hp).1.isUFormula,translate_exs hp.isUFormula,ih]

theorem cutTable_old_PA (a : M) {p : M} (hp : IsFormula ℒₒᵣ p) :
    Provable (𝗣𝗔 : ArithmeticTheory) (iff ℒₒᵣ p (cutTableTranslate a p)) := by
  rw [cutTableTranslate,cutTable_old_formula _ hp]
  exact (cutTable_identity a).id_provable_iff_translate Language.SymbolsStandard.oRing hp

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

include ax hU hA h0 in
omit [𝗘𝗤 L ⪯ U] in
theorem cutTable_old_readout (a : M) {p : M} (hp : IsFormula ℒₒᵣ p) :
    Hh (cutTableTranslate a p) ↔ Hh p := by
  have ht := cutInterpretationTable_translate_typed a (old_formula hp).1
  apply Iff.symm
  apply cutProof_PA_iff U ax ι hι ind oracle hU hA h0 hp ht
  exact relative_accepts_PA U ax ι hι ind oracle hU hA h0
    ((provable_iff_iff_tprovable hp ht).mp (cutTable_old_PA a hp))

end TruthLib.RigidityArithmeticUpper.CutLanguage
