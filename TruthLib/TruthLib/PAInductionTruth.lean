import TruthLib.PAAssignmentClosure
import Foundation.FirstOrder.Incompleteness.Definability
import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.PartialTruth

/-! # Truth of internally coded PA induction matrices -/
namespace TruthLib.PAInductionTruth
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Bootstrapping.Arithmetic (numeral numeral_semiterm qqAdd)
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem instance_zero_code :
    ((substCode (‘0’ : ArithmeticSemiterm ℕ 0) : ℕ) : M) =
      adjoin (numeral (0 : M)) 0 := by
  have h := Semiterm.quote_eq_encode' (V := M) ![(‘0’ : ArithmeticSemiterm ℕ 0)]
  unfold substCode
  rw [← h]
  simp [Matrix.constant_eq_singleton]

private theorem instance_step_code :
    ((substCode (‘#0 + 1’ : ArithmeticSemiterm ℕ 1) : ℕ) : M) =
      adjoin (qqAdd (^#0 : M) (numeral 1)) 0 := by
  have h := Semiterm.quote_eq_encode' (V := M) ![(‘#0 + 1’ : ArithmeticSemiterm ℕ 1)]
  unfold substCode
  rw [← h]
  simp [Matrix.constant_eq_singleton]

private noncomputable def succMatrix (K : M) :=
  substs1 ℒₒᵣ (qqAdd (^#0 : M) (numeral 1)) K

/-- Literal agreement with the actual Foundation PA axiom recognizer. -/
theorem indBodyVal_eq (K : M) :
    indBodyVal K =
      imp ℒₒᵣ (substs1 ℒₒᵣ (numeral 0) K)
        (imp ℒₒᵣ (qqAll (imp ℒₒᵣ K (succMatrix K))) (qqAll K)) := by
  simp only [indBodyVal, instance_zero_code, instance_step_code, substs1, succMatrix]

private theorem step_welltyped :
    IsSemiterm ℒₒᵣ (1 : M) (qqAdd (^#0 : M) (numeral 1)) := by
  simp [qqAdd]

private theorem matrix_welltyped {K : M} (hK : IsSemiformula ℒₒᵣ 1 K) :
    IsSemiformula ℒₒᵣ 1 (succMatrix K) :=
  hK.subst (show IsSemitermVec ℒₒᵣ 1 1 (adjoin _ (0 : M)) from by
    simpa only [zero_add] using (IsSemitermVec.cons_iff (k := (0 : M))).mpr
      ⟨step_welltyped, IsSemitermVec.nil (1 : M)⟩)

private theorem fvAssign_imp {f p q : M} (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) :
    fvAssign f (imp ℒₒᵣ p q) = imp ℒₒᵣ (fvAssign f p) (fvAssign f q) := by
  simp [imp, fvAssign_neg hp, fvAssign_or hp.neg hq]

private theorem fvAssign_succMatrix {f K : M} (hK : IsSemiformula ℒₒᵣ 1 K) :
    fvAssign f (succMatrix K) = succMatrix (fvAssign f K) := by
  rw [succMatrix, fvAssign_substs1 step_welltyped hK]
  have h : termFvAssign f (qqAdd (^#0 : M) (numeral 1)) = qqAdd (^#0 : M) (numeral 1) := by
    apply termFvAssign_eq_self
    refine .of_termShift_eq step_welltyped ?_
    unfold qqAdd
    have hv : IsUTermVec ℒₒᵣ 2 (?[(^#0 : M), numeral 1] : M) := by
      exact (IsSemitermVec.doubleton.mpr
        ⟨by simp, numeral_semiterm (n := (1 : M)) 1⟩).isUTerm
    rw [termShift_func (by simp) hv]
    rw [termShiftVec_cons₂ (by simp) (Bootstrapping.Arithmetic.numeral_uterm 1),
      termShift_bvar, Bootstrapping.Arithmetic.numeral_shift]
  rw [h, succMatrix]

private theorem fvAssign_indBodyVal {f K : M} (hK : IsSemiformula ℒₒᵣ 1 K) :
    fvAssign f (indBodyVal K) = indBodyVal (fvAssign f K) := by
  have hz : IsSemiformula ℒₒᵣ 0 (substs1 ℒₒᵣ (numeral 0) K) :=
    hK.subst (by simp)
  have hs := matrix_welltyped hK
  have hi : IsUFormula ℒₒᵣ (imp ℒₒᵣ K (succMatrix K)) := by simp [hK.isUFormula, hs.isUFormula]
  rw [indBodyVal_eq, fvAssign_imp hz.isUFormula (by simp [hi, hK.isUFormula]),
    fvAssign_imp (by simp [hi]) (by simp [hK.isUFormula]), fvAssign_all hi,
    fvAssign_all hK.isUFormula, fvAssign_imp hK.isUFormula hs.isUFormula, fvAssign_succMatrix hK]
  rw [fvAssign_substs1 (numeral_semiterm 0 0) hK, termFvAssign_numeral, indBodyVal_eq]

private theorem succMatrix_closed_term :
    (ℒₒᵣ).IsClosedSemiterm (1 : M) (qqAdd (^#0 : M) (numeral 1)) := by
  refine .of_termShift_eq step_welltyped ?_
  have hv : IsUTermVec ℒₒᵣ 2 (?[(^#0 : M), numeral 1] : M) :=
    (IsSemitermVec.doubleton.mpr ⟨by simp, numeral_semiterm (n := (1 : M)) 1⟩).isUTerm
  unfold qqAdd
  rw [termShift_func (by simp) hv, termShiftVec_cons₂ (by simp)
    (Bootstrapping.Arithmetic.numeral_uterm 1), termShift_bvar, Bootstrapping.Arithmetic.numeral_shift]

private theorem subst_closed {m K t : M} (hK : (ℒₒᵣ).IsSemisentence 1 K)
    (ht : (ℒₒᵣ).IsClosedSemiterm m t) :
    (ℒₒᵣ).IsSemisentence m (substs1 ℒₒᵣ t K) :=
  hK.subst (by simp [ht.isSemiterm]) (by simp [ht.isSemiterm.isUTerm, ht.termShift_eq])

private theorem succ_instance_eq {K : M} (hK : IsSemiformula ℒₒᵣ 1 K) (x : M) :
    substs1 ℒₒᵣ (numeral x) (succMatrix K) =
      substs1 ℒₒᵣ (qqAdd (numeral x) (numeral 1)) K := by
  have hw : IsSemitermVec ℒₒᵣ 1 0 (adjoin (numeral x) (0 : M)) := by simp
  have hstep : IsSemitermVec ℒₒᵣ 1 1 (adjoin (qqAdd (^#0 : M) (numeral 1)) (0 : M)) := by
    simpa only [zero_add] using (IsSemitermVec.cons_iff (k := (0 : M))).mpr
      ⟨step_welltyped, IsSemitermVec.nil (1 : M)⟩
  simp only [succMatrix, substs1]
  rw [substs_substs hK hw hstep, termSubstVec_cons₁ step_welltyped.isUTerm]
  congr 2
  have hv : IsUTermVec ℒₒᵣ 2 (?[(^#0 : M), numeral 1] : M) :=
    (IsSemitermVec.doubleton.mpr ⟨by simp, numeral_semiterm (n := (1 : M)) 1⟩).isUTerm
  unfold qqAdd
  rw [termSubst_func (by simp) hv, termSubstVec_cons₂ (by simp)
    (Bootstrapping.Arithmetic.numeral_uterm 1), termSubst_bvar,
    Bootstrapping.Arithmetic.numeral_substs hw]
  simp

private theorem substs1_imp {p q : M} (hp : IsSemiformula ℒₒᵣ 1 p)
    (hq : IsSemiformula ℒₒᵣ 1 q) (a : M) :
    substs1 ℒₒᵣ (numeral a) (imp ℒₒᵣ p q) =
      imp ℒₒᵣ (substs1 ℒₒᵣ (numeral a) p) (substs1 ℒₒᵣ (numeral a) q) := by
  have hw : IsSemitermVec ℒₒᵣ 1 0 (adjoin (numeral a) (0 : M)) := by simp
  unfold imp substs1
  rw [substs_or hp.isUFormula.neg hq.isUFormula, substs_neg hp hw]

/-- Internal truth induction on an already arithmetic-coded table. -/
def TraceInduction (T : M → Prop) : Prop :=
  ∀ w : M, 0 < len w → T w.[0] →
    (∀ i : M, i + 1 < len w → T w.[i] → T w.[i+1]) → ∀ i < len w, T w.[i]

/-- From induction on actual coded tables to induction on arbitrary arithmetic
instances of a fixed one-variable formula code (possibly nonstandard).
The graph used for the table does not contain the truth predicate. -/
theorem trace_induction_instances {T : M → Prop} (ind : TraceInduction T) (K : M)
    (z : T (substs1 ℒₒᵣ (numeral 0) K))
    (s : ∀ a : M, T (substs1 ℒₒᵣ (numeral a) K) →
      T (substs1 ℒₒᵣ (numeral (a+1)) K)) :
    ∀ a : M, T (substs1 ℒₒᵣ (numeral a) K) := by
  intro a
  obtain ⟨w, hw, hv⟩ := sigmaOne_skolem_vec
    (R := fun x y : M => y = substs1 ℒₒᵣ (numeral x) K)
    (by definability) (l := a + 1) (fun x _ => ⟨_, rfl⟩)
  have ha : a < len w := by simp [hw]
  have hz : 0 < len w := lt_of_le_of_lt zero_le ha
  rw [← hv a (by simp)]
  apply ind w hz
  · rw [hv 0 (by simp)]
    exact z
  · intro i hi h
    rw [hv (i+1) (by simpa [hw] using hi)]
    have hlt : i < a+1 := by
      have : i < len w := lt_of_lt_of_le (by simp) hi.le
      simpa [hw] using this
    exact s i (hv i hlt ▸ h)
  · exact ha

/-- The actual closed induction body at any internal one-variable
semisentence. The only same-value comparison needed is the zero-to-one
successor step, because Foundation uses the primitive 1 as its numeral for 1. -/
theorem indBodyVal_true {T : M → Prop}
    (impT : ∀ {p q : M}, (ℒₒᵣ).IsSentence p → (ℒₒᵣ).IsSentence q →
      (T (imp ℒₒᵣ p q) ↔ (T p → T q)))
    (allT : ∀ {p : M}, (ℒₒᵣ).IsSemisentence 1 p →
      (T (qqAll p) ↔ ∀ x : M, T (substs1 ℒₒᵣ (numeral x) p)))
    (zeroStep : ∀ {K : M}, (ℒₒᵣ).IsSemisentence 1 K →
      (T (substs1 ℒₒᵣ (qqAdd (numeral 0) (numeral 1)) K) ↔ T (substs1 ℒₒᵣ (numeral 1) K)))
    (ind : TraceInduction T) {K : M} (hK : (ℒₒᵣ).IsSemisentence 1 K) :
    T (indBodyVal K) := by
  have hk := hK.isSemiformula
  have hz := subst_closed hK (Language.IsClosedSemiterm.numeral 0 0)
  have hsucc : (ℒₒᵣ).IsSemisentence 1 (succMatrix K) := subst_closed hK succMatrix_closed_term
  have hstep : (ℒₒᵣ).IsSemisentence 1 (imp ℒₒᵣ K (succMatrix K)) := by
    exact Language.IsSemisentence.imp_iff.mpr ⟨hK, hsucc⟩
  have hsall : (ℒₒᵣ).IsSentence (qqAll (imp ℒₒᵣ K (succMatrix K))) :=
    Language.IsSemisentence.all_iff.mpr (by simpa only [zero_add] using hstep)
  have hkall : (ℒₒᵣ).IsSentence (qqAll K) := Language.IsSemisentence.all_iff.mpr (by simpa only [zero_add] using hK)
  rw [indBodyVal_eq, impT hz (Language.IsSemisentence.imp_iff.mpr ⟨hsall,hkall⟩),
    impT hsall hkall, allT hstep, allT hK]
  intro z s
  apply trace_induction_instances ind K z
  intro a ha
  have st := s a
  rw [substs1_imp hk hsucc.isSemiformula, impT (subst_closed hK (.numeral 0 a))
      (subst_closed hsucc (.numeral 0 a)), succ_instance_eq hk] at st
  have yes := st ha
  by_cases h : a = 0
  · subst a
    simpa using (zeroStep hK).mp yes
  · simpa only [Bootstrapping.Arithmetic.numeral_succ_pos (lt_of_le_of_ne zero_le (Ne.symm h)),
      Bootstrapping.Arithmetic.numeral_one] using yes

/-- Uniform axiom truth at arbitrary internally coded free assignments.
This evaluates the open induction matrix, not its arbitrary-length prefix. -/
theorem indBodyVal_true_under_assignment {T : M → Prop}
    (impT : ∀ {p q : M}, (ℒₒᵣ).IsSentence p → (ℒₒᵣ).IsSentence q →
      (T (imp ℒₒᵣ p q) ↔ (T p → T q)))
    (allT : ∀ {p : M}, (ℒₒᵣ).IsSemisentence 1 p →
      (T (qqAll p) ↔ ∀ x : M, T (substs1 ℒₒᵣ (numeral x) p)))
    (zeroStep : ∀ {K : M}, (ℒₒᵣ).IsSemisentence 1 K →
      (T (substs1 ℒₒᵣ (qqAdd (numeral 0) (numeral 1)) K) ↔ T (substs1 ℒₒᵣ (numeral 1) K)))
    (ind : TraceInduction T) {K : M} (hK : IsSemiformula ℒₒᵣ 1 K) (f : M) :
    T (fvAssign f (indBodyVal K)) := by
  rw [fvAssign_indBodyVal hK]
  exact indBodyVal_true impT allT zeroStep ind (PAAssignmentClosure.fvAssign_closes f hK)

/-- Standard single-instance regularity gives the only nonliteral
numeral comparison used by induction-axiom verification. -/
theorem zeroStep_of_REG {T : M → Prop}
    (reg : ∀ {K t u : M}, (ℒₒᵣ).IsSemisentence 1 K →
      (ℒₒᵣ).IsClosedSemiterm 0 t → (ℒₒᵣ).IsClosedSemiterm 0 u →
      termVal (0 : M) t = termVal (0 : M) u →
      (T (substs1 ℒₒᵣ t K) ↔ T (substs1 ℒₒᵣ u K)))
    {K : M} (hK : (ℒₒᵣ).IsSemisentence 1 K) :
    T (substs1 ℒₒᵣ (qqAdd (numeral 0) (numeral 1)) K) ↔ T (substs1 ℒₒᵣ (numeral 1) K) := by
  have h₀ : (ℒₒᵣ).IsClosedSemiterm (0 : M) (numeral 0) := .numeral _ _
  have h₁ : (ℒₒᵣ).IsClosedSemiterm (0 : M) (numeral 1) := .numeral _ _
  have h01 : (ℒₒᵣ).IsClosedSemiterm (0 : M) (qqAdd (numeral 0) (numeral 1)) := by
    have hv : IsUTermVec ℒₒᵣ 2 (?[(numeral (0 : M)), numeral 1] : M) :=
      (IsSemitermVec.doubleton.mpr ⟨h₀.isSemiterm, h₁.isSemiterm⟩).isUTerm
    apply Language.IsClosedSemiterm.of_termShift_eq
    · simp [qqAdd]
    · unfold qqAdd
      rw [termShift_func (by simp) hv, termShiftVec_cons₂ h₀.isSemiterm.isUTerm h₁.isSemiterm.isUTerm,
        h₀.termShift_eq, h₁.termShift_eq]
  refine reg hK h01 h₁ ?_
  rw [termVal_add h₀.isSemiterm.isUTerm h₁.isSemiterm.isUTerm]
  simp

end TruthLib.PAInductionTruth
