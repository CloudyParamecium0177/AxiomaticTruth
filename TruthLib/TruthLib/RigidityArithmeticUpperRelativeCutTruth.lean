import TruthLib.RigidityArithmeticUpperCutQuotes
import TruthLib.RigidityArithmeticUpperRelativeOldCongruence

/-! Exact ordinary arithmetic semantics at old numeral points in the
arithmetic reduct of the relative Cut model. -/
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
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
local notation "Hₕ" => RelativeHenkinSet U ι hι ind oracle
local notation "Nₕ" => relativeModelStructure U ι hι ind oracle hU hA h0
local notation "Domₕ" => RelativeDomain U ι hι ind oracle
local notation "valₕ" => relativeTermValue U ι hι ind oracle hU hA h0

private noncomputable def pack :
    (n : ℕ) → (Fin n → M) → M
  | 0, _ => 0
  | n+1, a => ppair (a 0) (pack n (Matrix.vecTail a))

private theorem nth_pack {n : ℕ} (a : Fin n → M) (i : Fin n) :
    (dec (pack n a)).[((i : ℕ) : M)] = a i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [pack]
    | succ j => simpa [pack,Nat.cast_succ,Matrix.vecTail] using ih (Matrix.vecTail a) j

private theorem vec_pack {n : ℕ} (a : Fin n → M) :
    henkinFvarVec (n : M) (pack n a) = matrixToVec (fun j => (^&(a j) : M)) := by
  apply nth_ext' (n : M) (by simp) (by simp)
  intro i hi
  obtain ⟨j,rfl⟩ := eq_nat_of_lt_nat hi
  have hj : j < n := by exact_mod_cast hi
  rw [nth_henkinFvarVec _ _ _ hi]
  exact (congrArg (fun y : M => (^&y : M)) (nth_pack a ⟨j,hj⟩)).trans
    (matrixToVec_nth (fun j => (^&(a j) : M)) ⟨j,hj⟩).symm

theorem relative_cut_truth_names {n : ℕ} (φ : ArithmeticSemisentence n) (a : Fin n → Domₕ) :
    Semiformula.Evalb (s := (Nₕ).lMap inclusion) a φ ↔
      Hₕ (((⌜φ⌝ : Bootstrapping.Semiformula M ℒₒᵣ n).subst
        (fun i => (Bootstrapping.Semiterm.fvar (a i).val : Term M ℒₒᵣ))).val) := by
  let : Tarski.Structure L Domₕ := Nₕ
  let names := fun i : Fin n => (a i).val
  have hmod := relative_quoted_formula_readout U ι hι ind oracle hU hA h0
    symbolsStandard (Semiformula.lMap inclusion φ) (pack n names) a (nth_pack names)
  rw [Semiformula.Evalb,Semiformula.eval_lMap,quoted_old_closed,RelativeHenkinSatisfies,vec_pack] at hmod
  rw [old_formula_subst (show IsSemiformula ℒₒᵣ (n : M) (⌜φ⌝ : M) from by simp)
    (show IsSemitermVec ℒₒᵣ (n : M) 0 (matrixToVec (fun i : Fin n => (^&(names i) : M))) from by
      exact isSemitermVec_matrixToVec (fun _ => by simp))] at hmod
  exact hmod

noncomputable def relativeCutPoint (a : M) : Domₕ := valₕ (cutNumeral a)

local notation "pₕ" => relativeCutPoint U ι hι ind oracle hU hA h0

private theorem numeralPoint_spec (a : M) :
    Hₕ ((𝕹 a : Term M ℒₒᵣ) ≐ Bootstrapping.Semiterm.fvar (pₕ a).val).val := by
  have h := relativeTermValue_spec U ι hι ind oracle hU hA h0 (cutNumeral a)
  have he : ((𝕹 a : Term M ℒₒᵣ) ≐ Bootstrapping.Semiterm.fvar (pₕ a).val).val =
      (Bootstrapping.Semiformula.equal (cutNumeral a)
        (Bootstrapping.Semiterm.fvar (pₕ a).val)).val := by
    simp [Bootstrapping.Semiformula.equal,quote_rel_def,cutNumeral]
    rfl
  rwa [he]

include ax in
/-- Disquotation for standard old formulas at arbitrary internal source
numerals in the actual enriched relative model. -/
theorem relative_cut_truth_numerals {n : ℕ} (φ : ArithmeticSemisentence n) (a : Fin n → M) :
    Semiformula.Evalb (s := (Nₕ).lMap inclusion) (pₕ ∘ a) φ ↔
      Hₕ (((⌜φ⌝ : Bootstrapping.Semiformula M ℒₒᵣ n).subst
        (fun i => (𝕹 (a i) : Term M ℒₒᵣ))).val) := by
  apply (relative_cut_truth_names U ι hι ind oracle hU hA h0 φ (pₕ ∘ a)).trans
  exact (relative_old_subst_congr U ax ι hι ind oracle hU hA h0 ⌜φ⌝
    (fun i => 𝕹 (a i)) (fun i => Bootstrapping.Semiterm.fvar (pₕ (a i)).val)
    (fun i => numeralPoint_spec U ι hι ind oracle hU hA h0 (a i))).symm

/-- Exactly the old, standard-template, arithmetic elementary diagram.
The formula is standard; its old numeral parameters may be arbitrary
elements of the nonstandard source. -/
def ArithmeticDiagramAccepted : Prop :=
  ∀ (n : ℕ) (φ : ArithmeticSemisentence n) (a : Fin n → M),
    (M ⊧/a φ) →
    oracle.Evalb ![(((⌜φ⌝ : Bootstrapping.Semiformula M ℒₒᵣ n).subst
      (fun i => (𝕹 (a i) : Term M ℒₒᵣ))).val)]

include ax in
theorem relative_cut_elementary_semantics (hDiag : ArithmeticDiagramAccepted (M := M) oracle)
    {n : ℕ} (φ : ArithmeticSemisentence n) (a : Fin n → M) :
    Semiformula.Evalb (s := (Nₕ).lMap inclusion) (pₕ ∘ a) φ ↔ (M ⊧/a φ) := by
  have up (ψ : ArithmeticSemisentence n) (h : M ⊧/a ψ) :
      Semiformula.Evalb (s := (Nₕ).lMap inclusion) (pₕ ∘ a) ψ :=
    (relative_cut_truth_numerals U ax ι hι ind oracle hU hA h0 ψ a).mpr <|
      relativeHenkinSet_oracle_axiom U ι hι ind oracle hU hA h0 (hDiag n ψ a h)
  constructor
  · intro h
    by_contra hf
    have hn := up (∼φ) (by simpa using hf)
    exact (by simpa using hn : ¬Semiformula.Evalb (s := (Nₕ).lMap inclusion) (pₕ ∘ a) φ) h
  · exact up φ

end TruthLib.RigidityArithmeticUpper.CutLanguage
