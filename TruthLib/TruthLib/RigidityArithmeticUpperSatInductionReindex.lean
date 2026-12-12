import TruthLib.RigidityArithmeticUpperSatNativeInduction
import TruthLib.RigidityArithmeticUpperSatLiteralClosed

/-! Literal native formulas of standard arity can be reindexed inside
an internally coded target induction matrix. Evaluation is by the
actual relative assignment, including source numeral parameters. -/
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
local notation "D" => RelativeDomain U ι hι ind oracle
local notation "S" => RelativeHenkinSatisfies U ι hι ind oracle
local notation "H" => RelativeHenkinSet U ι hι ind oracle
local notation "N" => relativeModelStructure U ι hι ind oracle hU hA h0
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0

omit [𝗘𝗤 CutLanguage.L ⪯ U] in
theorem relative_packed_native {n : ℕ} (P : Bootstrapping.Semiformula M ℒₒᵣ n) (x : Fin n → M) :
    S P.val (n:M) (packNames n x) ↔
      H (P.subst (fun i => (Bootstrapping.Semiterm.fvar (x i) : Term M ℒₒᵣ))).val := by
  unfold RelativeHenkinSatisfies
  rw [old_subst P.isSemiformula (isSemitermVec_henkinFvarVec ℒₒᵣ _ _),packNames_fvarVec]
  rfl

omit [𝗘𝗤 CutLanguage.L ⪯ U] in
theorem relative_bound_reindex {n m : ℕ} (P : Bootstrapping.Semiformula M ℒₒᵣ n)
    (η : Fin n → Fin m) (x : Fin m → M) :
    S (P.subst (fun i => Bootstrapping.Semiterm.bvar (η i))).val
      (m:M) (packNames m x) ↔ S P.val (n:M) (packNames n (x ∘ η)) := by
  rw [relative_packed_native U ι hι ind oracle,relative_packed_native U ι hι ind oracle,
    Bootstrapping.Semiformula.substs_substs]
  let w : Bootstrapping.SemitermVec M ℒₒᵣ m 0 := fun j => Bootstrapping.Semiterm.fvar (x j)
  have eq : (fun i : Fin n => (Bootstrapping.Semiterm.bvar (η i)).subst w) =
      (fun i : Fin n => Bootstrapping.Semiterm.fvar ((x ∘ η) i)) := by
    funext i
    exact Bootstrapping.Semiterm.substs_bvar (η i) w
  change H (P.subst (fun i => (Bootstrapping.Semiterm.bvar (η i)).subst w)).val ↔
    H (P.subst (fun i => Bootstrapping.Semiterm.fvar ((x ∘ η) i) : Bootstrapping.SemitermVec M ℒₒᵣ n 0)).val
  rw [eq]

include ax hU hA h0 in
theorem relative_numeral_reindex {n m : ℕ} (P : Bootstrapping.Semiformula M ℒₒᵣ (n+1))
    (a : M) (η : Fin n → Fin m) (x : Fin m → D) :
    S (P.subst (Fin.cases (𝕹 a) (fun i => Bootstrapping.Semiterm.bvar (η i)))).val
      (m:M) (packNames m (fun i => (x i).val)) ↔
    S P.val ((n+1:ℕ):M) (packNames (n+1) (Fin.cases (point a).val (fun i => (x (η i)).val))) := by
  rw [relative_packed_native U ι hι ind oracle,relative_packed_native U ι hι ind oracle,
    Bootstrapping.Semiformula.substs_substs]
  apply relative_old_subst_congr U ax ι hι ind oracle hU hA h0
  intro i
  cases i using Fin.cases with
  | zero =>
    change H (((𝕹 a : Bootstrapping.Semiterm M ℒₒᵣ m).subst
      (fun i => Bootstrapping.Semiterm.fvar (x i).val)) ≐ Bootstrapping.Semiterm.fvar (point a).val).val
    rw [Bootstrapping.Arithmetic.subst_numeral]
    have h := relativeTermValue_spec U ι hι ind oracle hU hA h0 (cutNumeral a)
    have e : ((𝕹 a : Term M ℒₒᵣ) ≐ Bootstrapping.Semiterm.fvar (point a).val).val =
        (Bootstrapping.Semiformula.equal (cutNumeral a) (Bootstrapping.Semiterm.fvar (point a).val)).val := by
      simp [Bootstrapping.Semiformula.equal,quote_rel_def,cutNumeral]
      rfl
    rwa [e]
  | succ j =>
    let v : Term M ℒₒᵣ := Bootstrapping.Semiterm.fvar (x (η j)).val
    change H (((Bootstrapping.Semiterm.bvar (η j) : Bootstrapping.Semiterm M ℒₒᵣ m).subst
      (fun i => Bootstrapping.Semiterm.fvar (x i).val)) ≐ v).val
    rw [Bootstrapping.Semiterm.substs_bvar]
    exact relative_accepts_PA U ax ι hι ind oracle hU hA h0 (tprovable_equal_refl (𝗣𝗔 : ArithmeticTheory) v)

private theorem vec_no_free_names {n m : ℕ} (w : Bootstrapping.SemitermVec M ℒₒᵣ n m)
    (hw : ∀ i, (w i).shift = w i) :
    termShiftVec ℒₒᵣ (n:M) (matrixToVec fun i => (w i).val) =
      matrixToVec fun i => (w i).val := by
  have hv : IsSemitermVec ℒₒᵣ (n:M) (m:M) (matrixToVec fun i => (w i).val) := w.isSemitermVec
  apply nth_ext' (n:M) (by simp [hv.isUTerm]) hv.lh
  intro i hi
  obtain ⟨j,rfl⟩ := eq_nat_of_lt_nat hi
  have hj : j < n := by exact_mod_cast hi
  rw [nth_termShiftVec hv.isUTerm hi,matrixToVec_nth (fun k => (w k).val) ⟨j,hj⟩]
  exact congrArg (fun t : Bootstrapping.Semiterm M ℒₒᵣ m => t.val) (hw ⟨j,hj⟩)

theorem subst_no_free_names {n m : ℕ} (P : Bootstrapping.Semiformula M ℒₒᵣ n)
    (hP : (ℒₒᵣ).IsSemisentence (n:M) P.val) (w : Bootstrapping.SemitermVec M ℒₒᵣ n m)
    (hw : ∀ i, (w i).shift = w i) :
    (ℒₒᵣ).IsSemisentence (m:M) (P.subst w).val :=
  hP.subst w.isSemitermVec (vec_no_free_names w hw)

theorem reindex_no_free_names {n m : ℕ} (P : Bootstrapping.Semiformula M ℒₒᵣ n)
    (hP : (ℒₒᵣ).IsSemisentence (n:M) P.val) (η : Fin n → Fin m) :
    (ℒₒᵣ).IsSemisentence (m:M) (P.subst (fun i => Bootstrapping.Semiterm.bvar (η i))).val :=
  subst_no_free_names P hP _ fun _ => by simp

theorem numeral_reindex_no_free_names {n m : ℕ} (P : Bootstrapping.Semiformula M ℒₒᵣ (n+1))
    (hP : (ℒₒᵣ).IsSemisentence ((n+1:ℕ):M) P.val) (a : M) (η : Fin n → Fin m) :
    (ℒₒᵣ).IsSemisentence (m:M)
      (P.subst (Fin.cases (𝕹 a) (fun i => Bootstrapping.Semiterm.bvar (η i)))).val := by
  apply subst_no_free_names P hP
  intro i
  cases i using Fin.cases <;> ext <;> simp [Bootstrapping.Semiterm.shift,numeral_shift]

end TruthLib.RigidityArithmeticUpper.SatBlock
