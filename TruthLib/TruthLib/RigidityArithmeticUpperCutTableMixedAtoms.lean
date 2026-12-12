import TruthLib.RigidityArithmeticUpperCutTableAtomic
import TruthLib.RigidityArithmeticUpperCutInternalTableReadout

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
local notation "Lc" => literalCutSat U ι hι ind oracle
set_option linter.style.haveILetI false

noncomputable def mixedRelation (a : M) (R : L.Rel 2) (x y : Dh) : Prop :=
  match R with
  | .inl .eq => x = y
  | .inl .lt => @Tarski.Structure.rel ℒₒᵣ Dh
      ((relativeModelStructure U ι hι ind oracle hU hA h0).lMap inclusion) 2 Language.LT.lt ![x,y]
  | .inr .sat => Lc a x y

include hU hA h0 in
theorem cutTable_row_real (a : M) (R : L.Rel 2) (x y : Dh) :
    Sh (tableRel (cutInterpretationTable a) (2:M) (⌜R⌝ : M)) 2
      (packNames 2 ![x.val,y.val]) ↔ mixedRelation U ι hι ind oracle hU hA h0 a R x y := by
  letI := Ar
  have he : (fun i : Fin 2 => ((![x,y] : Fin 2 → Dh) i).val) = ![x.val,y.val] := by
    apply funext; simp [Fin.forall_fin_succ]
  rcases R with R|R
  · cases R with
    | eq =>
      have hq := relative_packed_old_quote U ι hι ind oracle hU hA h0 cutEqFormula ![x,y]
      rw [he,←relativeCutORing_structure U ι hι ind oracle hU hA h0] at hq
      have ec : (⌜(show L.Rel 2 from .inl .eq)⌝ : M) = (0:ℕ) := by
        rw [quote_rel_def]; rfl
      rw [tableRel,ec]
      rw [Nat.cast_zero]
      change Sh ((cutInterpretationTable a).[1].[⟪(2:M),0⟫]) 2 _ ↔ _
      rw [cutInterpretationTable_eq]
      exact hq
    | lt =>
      have hq := relative_packed_old_quote U ι hι ind oracle hU hA h0 cutLtFormula ![x,y]
      rw [he] at hq
      have ec : (⌜(show L.Rel 2 from .inl .lt)⌝ : M) = (1:ℕ) := by
        rw [quote_rel_def]; rfl
      rw [tableRel,ec]
      change Sh ((cutInterpretationTable a).[1].[⟪(2:M),((1:ℕ):M)⟫]) 2 _ ↔ _
      rw [Nat.cast_one,cutInterpretationTable_lt]
      simp [cutLtFormula,Semiformula.Operator.val,Semiformula.Operator.LT.sentence_eq,Function.comp_def] at hq
      exact hq
  · cases R
    have ec : (⌜(show L.Rel 2 from .inr .sat)⌝ : M) = (2:ℕ) := by
      rw [quote_rel_def]; rfl
    rw [ec]
    change Sh (tableRel (cutInterpretationTable a) (2:M) ((2:ℕ):M)) 2 _ ↔ _
    rw [Nat.cast_ofNat]
    exact cutTable_sat_denotes U ι hι ind oracle a x y

include ax hU hA h0 in
theorem cutTable_mixed_atom (a n s : M) (R : L.Rel 2) {v : Fin 2 → M}
    (ht : ∀ i, IsSemiterm L n (v i)) :
    Sh (cutTableTranslate a (^rel ((2:ℕ):M) ⌜R⌝ (matrixToVec v))) n s ↔
      mixedRelation U ι hι ind oracle hU hA h0 a R (vv a (termInstance (ht 0) s))
        (vv a (termInstance (ht 1) s)) := by
  rw [cutTable_binary_assignment U ax ι hι ind oracle hU hA h0 a n s R ht]
  simpa only [Nat.cast_ofNat] using
    cutTable_row_real U ι hι ind oracle hU hA h0 a R
      (vv a (termInstance (ht 0) s)) (vv a (termInstance (ht 1) s))

include ax hU hA h0 in
theorem cutTable_mixed_natom (a n s : M) (R : L.Rel 2) {v : Fin 2 → M}
    (ht : ∀ i, IsSemiterm L n (v i)) :
    Sh (cutTableTranslate a (^nrel ((2:ℕ):M) ⌜R⌝ (matrixToVec v))) n s ↔
      ¬ mixedRelation U ι hι ind oracle hU hA h0 a R (vv a (termInstance (ht 0) s))
        (vv a (termInstance (ht 1) s)) := by
  have hR : L.IsRel (((2:ℕ):M)) (⌜R⌝ : M) := codeIn_rel_quote R
  have hv := isSemitermVec_matrixToVec ht
  have hp := IsSemiformula.rel.mpr ⟨hR,hv⟩
  rw [← neg_rel hR hv.isUTerm,cutTable_readout_neg U ι hι ind oracle hU hA h0 a n _ s hp,
    cutTable_mixed_atom U ax ι hι ind oracle hU hA h0 a n s R ht]

local notation "NN" => relativeModelStructure U ι hι ind oracle hU hA h0

include ax hU hA h0 in
theorem cutTable_literal_eq (a n s : M) {v : Fin 2 → M}
    (ht : ∀ i, IsSemiterm L n (v i)) :
    Sh (cutTableTranslate a (^rel (2:M) 0 (matrixToVec v))) n s ↔
      (vv a (termInstance (ht 0) s)) = (vv a (termInstance (ht 1) s)) := by
  have hh := cutTable_mixed_atom U ax ι hι ind oracle hU hA h0 a n s
    (show L.Rel 2 from .inl .eq) ht
  have ec : (⌜(show L.Rel 2 from .inl .eq)⌝ : M) = (0:ℕ) := by
    rw [quote_rel_def]; rfl
  rw [ec] at hh
  simpa only [mixedRelation,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh

include ax hU hA h0 in
theorem cutTable_literal_lt (a n s : M) {v : Fin 2 → M}
    (ht : ∀ i, IsSemiterm L n (v i)) :
    Sh (cutTableTranslate a (^rel (2:M) 1 (matrixToVec v))) n s ↔
      @Tarski.Structure.rel ℒₒᵣ Dh ((NN).lMap inclusion) 2 Language.LT.lt ![(vv a (termInstance (ht 0) s)),(vv a (termInstance (ht 1) s))] := by
  have hh := cutTable_mixed_atom U ax ι hι ind oracle hU hA h0 a n s
    (show L.Rel 2 from .inl .lt) ht
  have ec : (⌜(show L.Rel 2 from .inl .lt)⌝ : M) = (1:ℕ) := by
    rw [quote_rel_def]; rfl
  rw [ec] at hh
  simpa only [mixedRelation,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh

include ax hU hA h0 in
theorem cutTable_literal_sat (a n s : M) {v : Fin 2 → M}
    (ht : ∀ i, IsSemiterm L n (v i)) :
    Sh (cutTableTranslate a (^rel (2:M) 2 (matrixToVec v))) n s ↔
      Lc a (vv a (termInstance (ht 0) s)) (vv a (termInstance (ht 1) s)) := by
  have hh := cutTable_mixed_atom U ax ι hι ind oracle hU hA h0 a n s
    (show L.Rel 2 from .inr .sat) ht
  have ec : (⌜(show L.Rel 2 from .inr .sat)⌝ : M) = (2:ℕ) := by
    rw [quote_rel_def]; rfl
  rw [ec] at hh
  simpa only [mixedRelation,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh

end TruthLib.RigidityArithmeticUpper.CutLanguage
