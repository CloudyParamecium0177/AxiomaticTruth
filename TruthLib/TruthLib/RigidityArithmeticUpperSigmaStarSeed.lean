import TruthLib.RigidityArithmeticUpperRelativeCutDisj
import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.PartialTruth

/-! Exact standard-level lowering test for Σ*. The actual internally long
predecessor disjunction is accepted by the native bounded parser/reader.
This file does not define a variable-level Σ* normalizer or replace its
alternation cutoff by formula depth. -/
namespace TruthLib.RigidityArithmeticUpper.SigmaStarSeed
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def predecessorDisj (b : M) : M :=
  qqDisj (substItr ((^#(0:M)) ∷ 0) ((^#(1:M)) ^= (^#(0:M))) b)

instance predecessorDisj.definable : 𝚺ᴬ₁-Function₁ (predecessorDisj : M → M) := by
  unfold predecessorDisj
  definability

@[simp] theorem predecessorDisj_zero : predecessorDisj (0 : M) = ^⊥ := by
  simp [predecessorDisj]

theorem predecessorDisj_succ (b : M) :
    predecessorDisj (b+1) = ((^#(0:M)) ^= numeral b) ^⋎ predecessorDisj b := by
  let p : Bootstrapping.Semiformula M ℒₒᵣ 2 :=
    (Bootstrapping.Semiterm.bvar 1 ≐ Bootstrapping.Semiterm.bvar 0)
  let w : Bootstrapping.SemitermVec M ℒₒᵣ 1 1 := ![Bootstrapping.Semiterm.bvar 0]
  have h (x : M) : predecessorDisj x = (p.substItrDisj w x).val := by
    simp [predecessorDisj,p,w]
  rw [h,h]
  simp [p,w]

theorem predecessorDisj_bounded (b : M) : IsBounded (predecessorDisj b) := by
  induction b using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ b ih => simp [predecessorDisj_succ,qqEQ,ih]

theorem predecessorDisj_wellFormed (b : M) : IsSemiformula ℒₒᵣ 1 (predecessorDisj b) := by
  induction b using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ b ih => simp [predecessorDisj_succ,qqEQ,ih]

noncomputable def predecessorMatrix (b : M) : M :=
  ((^#(0:M)) ^≮ numeral b) ^⋎ predecessorDisj b

theorem predecessorMatrix_bounded (b : M) : IsBounded (predecessorMatrix b) := by
  simp [predecessorMatrix,qqNLT,predecessorDisj_bounded]

theorem predecessorDisj_disquotation (b e : M) :
    BoundedSatisfied e (predecessorDisj b) ↔ ∃ i < b, e.[0] = i := by
  induction b using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ b ih =>
    rw [predecessorDisj_succ,BoundedSatisfied.or_iff
      (show IsBounded ((^#(0:M)) ^= numeral b) by simp [qqEQ])
      (show IsUFormula ℒₒᵣ ((^#(0:M)) ^= numeral b) by simp [qqEQ])
      (predecessorDisj_bounded b) (predecessorDisj_wellFormed b).isUFormula,
      BoundedSatisfied.eq_iff (by simp) (by simp), termVal_bvar, termVal_numeral,ih]
    constructor
    · rintro (h | ⟨i,hi,h⟩)
      · exact ⟨b,lt_add_one _,h⟩
      · exact ⟨i,hi.trans (lt_add_one _),h⟩
    · rintro ⟨i,hi,h⟩
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hi | rfl
      · exact Or.inr ⟨i,hi,h⟩
      · exact Or.inl h

theorem predecessorMatrix_disquotation (b e : M) :
    BoundedSatisfied e (predecessorMatrix b) ↔ (e.[0] < b → ∃ i < b, e.[0] = i) := by
  rw [predecessorMatrix,BoundedSatisfied.or_iff
    (show IsBounded ((^#(0:M)) ^≮ numeral b) by simp [qqNLT])
    (show IsUFormula ℒₒᵣ ((^#(0:M)) ^≮ numeral b) by simp [qqNLT])
    (predecessorDisj_bounded b) (predecessorDisj_wellFormed b).isUFormula,
    BoundedSatisfied.nlt_iff (by simp) (by simp), termVal_bvar, termVal_numeral,
    predecessorDisj_disquotation]
  tauto

theorem predecessorMatrix_true (b e : M) : BoundedSatisfied e (predecessorMatrix b) :=
  (predecessorMatrix_disquotation b e).mpr fun h => ⟨e.[0],h,rfl⟩

theorem oldCutPredecessors_prenex (b : M) :
    (CutLanguage.oldCutPredecessors b).val = qqToPrenex 𝚷 1 (predecessorMatrix b) := by
  have hD := (CutLanguage.cutDisj_literal b).symm
  unfold CutLanguage.oldCutPredecessors
  simp only [Bootstrapping.Semiformula.val_all, Bootstrapping.Semiformula.val_imp,
    val_lessThan, Bootstrapping.Arithmetic.val_numeral, Bootstrapping.Semiterm.bvar_val]
  rw [hD]
  change qqAll (imp ℒₒᵣ ((^#(0:M)) ^< numeral b) (predecessorDisj b)) =
    qqAll (predecessorMatrix b)
  rw [imp, Bootstrapping.Arithmetic.neg_lt (by simp) (Arithmetic.numeral_uterm _)]
  rfl

theorem oldCutPredecessors_PiOne (b : M) :
    IsPrenexHierarchy 𝚷 1 (CutLanguage.oldCutPredecessors b).val := by
  rw [oldCutPredecessors_prenex]
  exact isPrenexHierarchy_iff_exists_qqToPrenex.mpr ⟨_,rfl,predecessorMatrix_bounded b⟩

theorem oldCutPredecessors_satPiOne (b e : M) :
    PrenexFormulaSatisfied 𝚷 1 e (CutLanguage.oldCutPredecessors b).val := by
  rw [oldCutPredecessors_prenex]
  exact ⟨_,le_qqToPrenex,rfl,fun a => predecessorMatrix_true b (a ∷ e)⟩

end TruthLib.RigidityArithmeticUpper.SigmaStarSeed
