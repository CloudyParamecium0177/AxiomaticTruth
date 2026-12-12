import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.Provable
import Foundation.FirstOrder.Incompleteness.Reflection.Uniform

/-! Compress arbitrary internally finite conjunctions of instances of one
standard arithmetical template. The resulting formula is an instance of a
single fixed template, not one whose Boolean depth depends on the list. -/
namespace TruthLib.RigidityArithmeticUpper
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {T : ArithmeticTheory} [T.Δ₁] [𝗜𝚺₁ ⪯ T]

noncomputable def foldTruth (G : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “s. ∀ l, !lenDef.val l s → ∀ i < l, ∀ q, !nthDef.val q s i → !G q”

@[simp] theorem eval_foldTruth (G : ArithmeticSemisentence 1) (s : M) :
    (M ⊧/![s] (foldTruth G)) ↔ ∀ i < len s, M ⊧/![s.[i]] G := by
  simp [foldTruth]

private theorem eval_foldTruth_cons (G : ArithmeticSemisentence 1) (x s : M) :
    (M ⊧/![x ∷ s] (foldTruth G)) ↔ (M ⊧/![x] G) ∧ (M ⊧/![s] (foldTruth G)) := by
  simp only [eval_foldTruth, len_adjoin]
  constructor
  · intro h
    exact ⟨by simpa using h 0 (by simp), fun i hi => by simpa using h (i+1) (by simpa using hi)⟩
  · rintro ⟨hx, hs⟩ i hi
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · simpa using hx
    · simpa using hs i (by simpa using hi)

noncomputable def inst (G : ArithmeticSemisentence 1) (x : M) : Bootstrapping.Formula M ℒₒᵣ :=
  (⌜G⌝ : Bootstrapping.Semiformula M ℒₒᵣ 1).subst (fun _ => 𝕹 x)

instance inst_definable (G : ArithmeticSemisentence 1) :
    𝚺ᴬ₁-Function₁ (fun x : M => (inst G x).val) := by
  have eq (x : M) : (inst G x).val = substs1 ℒₒᵣ (numeral x) ⌜G⌝ := by
    simp [inst, substs1, Matrix.constant_eq_singleton]
    rfl
  have hh : (fun x : M => (inst G x).val) = (fun x => substs1 ℒₒᵣ (numeral x) ⌜G⌝) := funext eq
  rw [hh]
  definability

private def adjoinSigma : 𝚺ᴬ₁.Semisentence 3 := .mkSigma adjoinDef.val (by simp)

private noncomputable def foldStep (G : ArithmeticSemisentence 1) : ArithmeticSemisentence 3 :=
  adjoinSigma.val 🡒 (((foldTruth G)/[#0]) 🡘 (G/[#1] ⋏ (foldTruth G)/[#2]))

theorem internal_fold_empty (G : ArithmeticSemisentence 1) :
    T.internalize M ⊢ inst (foldTruth G) 0 := by
  let φ : ArithmeticSemisentence 1 := “s. s = 0” 🡒 foldTruth G
  have h := tprovable_subst_of_models (T := T) (φ := φ)
    (by
      intro W _ _ e
      have hvec : e = ![e 0] := by
        funext j
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        rfl
      rw [hvec]
      simp [φ, LogicalConnective.Prop.arrow_eq]
      intro hz
      simp [hz])
    (![𝕹 0] : Bootstrapping.SemitermVec M ℒₒᵣ 1 0)
  have h' : T.internalize M ⊢ Bootstrapping.Semiformula.equal (𝕹 (0 : M)) (𝕹 0) :=
    tprovable_equal_refl _ _
  have hh : T.internalize M ⊢ Bootstrapping.Semiformula.equal (𝕹 (0 : M)) (𝕹 0) 🡒 inst (foldTruth G) 0 := by
    simpa [φ, inst, Matrix.constant_eq_singleton] using h
  exact hh ⨀ h'

theorem internal_fold_cons (G : ArithmeticSemisentence 1) (x s : M) :
    T.internalize M ⊢ inst (foldTruth G) (x ∷ s) 🡘 (inst G x ⋏ inst (foldTruth G) s) := by
  have h := tprovable_subst_of_models (T := T) (φ := foldStep G)
    (by
      intro W _ _ e
      simpa [foldStep, adjoinSigma, LogicalConnective.Prop.arrow_eq] using
        (fun hw : e 0 = e 1 ∷ e 2 => hw ▸ (by simpa only [eval_foldTruth] using eval_foldTruth_cons G (e 1) (e 2))))
    ![𝕹(x ∷ s), 𝕹 x, 𝕹 s]
  have hd := tprovable_subst_numeral_of_sigma1 (T := T) adjoinSigma
    (w := ![x ∷ s,x,s]) (by simp [adjoinSigma])
  have hv : (fun i : Fin 3 => (𝕹 (![x ∷ s, x, s] i) : Term M ℒₒᵣ)) =
      ![𝕹 (x ∷ s), 𝕹 x, 𝕹 s] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k => have hk : k = 0 := Subsingleton.elim _ _; subst k; rfl
  rw [hv] at hd
  have hh : T.internalize M ⊢
      (⌜adjoinSigma.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 3).subst ![𝕹 (x ∷ s), 𝕹 x, 𝕹 s] 🡒
        (inst (foldTruth G) (x ∷ s) 🡘 (inst G x ⋏ inst (foldTruth G) s)) := by
    simpa [foldStep, inst, typed_quote_rew_subst, Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail]
      using h
  exact hh ⨀ hd

set_option maxHeartbeats 2000000 in
/-- Internally finite conjunctions of possibly nonstandard premise codes
can be compressed to a fixed arithmetic template, provided each component
has an internal proof of its biconditional with the appropriate template
instance. The fold itself uses arithmetic induction on real proof
existence, even when the list has nonstandard length. -/
theorem internal_fold_list (G : ArithmeticSemisentence 1) (ps xs : M)
    (length : len ps = len xs)
    (typed : ∀ i < len ps, IsFormula ℒₒᵣ ps.[i])
    (each : ∀ i < len ps, Provable T (Bootstrapping.iff ℒₒᵣ ps.[i] (inst G xs.[i]).val)) :
    Provable T (Bootstrapping.iff ℒₒᵣ (qqConj ps) (inst (foldTruth G) xs).val) := by
  have H (k : M) : k ≤ len ps → Provable T
      (Bootstrapping.iff ℒₒᵣ (qqConj (takeLast ps k)) (inst (foldTruth G) (takeLast xs k)).val) := by
    induction k using ISigma1.sigma1_succ_induction
    · have aux : 𝚺ᴬ₁-Function₁ (fun k : M => (inst (foldTruth G) (takeLast xs k)).val) :=
        Bounding.HierarchySymbol.DefinableFunction₁.comp (F := fun x : M => (inst (foldTruth G) x).val)
          (by definability)
      let F : M → M := fun k => (inst (foldTruth G) (takeLast xs k)).val
      have : 𝚺ᴬ₁-Function₁ F := aux
      change 𝚺ᴬ₁-Predicate fun k : M => k ≤ len ps → Provable T
        (Bootstrapping.iff ℒₒᵣ (qqConj (takeLast ps k)) (F k))
      definability
    case zero =>
      intro _
      simp only [takeLast_zero, qqConj_nil]
      have h : T.internalize M ⊢ (⊤ : Bootstrapping.Formula M ℒₒᵣ) 🡘 inst (foldTruth G) 0 := by
        have h0 := internal_fold_empty (M := M) (T := T) G
        cl_prover [h0]
      exact tprovable_iff_provable.mp h
    case succ k ih =>
      intro hk
      have hkl := lt_iff_succ_le.mpr hk
      have hxk : k < len xs := length ▸ hkl
      have hi : len ps - (k + 1) < len ps := tsub_lt_self ((zero_le (a := k)).trans_lt hkl) (by simp)
      rw [takeLast_succ_of_lt hkl, takeLast_succ_of_lt hxk, ← length, qqConj_cons]
      let idx := len ps - (k + 1)
      let p : Bootstrapping.Formula M ℒₒᵣ := ⟨ps.[idx], typed idx hi⟩
      have hh := ih hkl.le
      have ht : IsFormula ℒₒᵣ (qqConj (takeLast ps k)) := by
        have ha := hh.toDerivable.isFormulaSet
          (Bootstrapping.iff ℒₒᵣ (qqConj (takeLast ps k)) (inst (foldTruth G) (takeLast xs k)).val)
          (by simp)
        exact (IsSemiformula.iff.mp ha).1
      let tail : Bootstrapping.Formula M ℒₒᵣ := ⟨qqConj (takeLast ps k), ht⟩
      have tp : T.internalize M ⊢ p 🡘 inst G xs.[idx] := tprovable_iff_provable.mpr (each idx hi)
      have tt : T.internalize M ⊢ tail 🡘 inst (foldTruth G) (takeLast xs k) :=
        tprovable_iff_provable.mpr hh
      have tc := internal_fold_cons (T := T) G xs.[idx] (takeLast xs k)
      have result : T.internalize M ⊢ p ⋏ tail 🡘 inst (foldTruth G) (xs.[idx] ∷ takeLast xs k) := by
        cl_prover [tp, tt, tc]
      exact tprovable_iff_provable.mp result
  have h := H (len ps) le_rfl
  rw [takeLast_len_self, length, takeLast_len_self] at h
  exact h

/-- Relative reflection for a proof from a literal conjunction, once its
premises and conclusion admit the indicated internal truth compiler.
Both the premise list and its proof may have nonstandard length. The
reflection instance itself has a single, fixed standard formula. -/
theorem reflected_fold {G Q : ArithmeticSemisentence 1} {p y ps xs : M}
    (reflects : M↓[ℒₒᵣ] ⊧* (𝗥𝗙𝗡[(fun {_} _ => True)] T))
    (hlen : len ps = len xs)
    (htyped : ∀ i < len ps, IsFormula ℒₒᵣ ps.[i])
    (hEach : ∀ i < len ps, Provable T (Bootstrapping.iff ℒₒᵣ ps.[i] (inst G xs.[i]).val))
    (hq : IsFormula ℒₒᵣ p)
    (hConclusion : Provable T (Bootstrapping.iff ℒₒᵣ p (inst Q y).val))
    (hp : Provable T (Bootstrapping.imp ℒₒᵣ (qqConj ps) p))
    (hTruth : ∀ i < len xs, M ⊧/![xs.[i]] G) :
    M ⊧/![y] Q := by
  let ψ : ArithmeticSemisentence 2 := (foldTruth G)/[#0] 🡒 Q/[#1]
  have hψ : M ⊧/![] (T.uniformReflectionSchema ψ) := by
    apply models_iff.mp
    exact (models_theory_iff.mp reflects) _ ⟨2, ψ, trivial, rfl⟩
  have hfold := internal_fold_list (T := T) G ps xs hlen htyped hEach
  have ht := (IsSemiformula.iff.mp (hfold.toDerivable.isFormulaSet
    (Bootstrapping.iff ℒₒᵣ (qqConj ps) (inst (foldTruth G) xs).val) (by simp))).1
  let A : Bootstrapping.Formula M ℒₒᵣ := ⟨qqConj ps, ht⟩
  let B : Bootstrapping.Formula M ℒₒᵣ := ⟨p, hq⟩
  have hA : T.internalize M ⊢ A 🡘 inst (foldTruth G) xs := tprovable_iff_provable.mpr hfold
  have hB : T.internalize M ⊢ B 🡘 inst Q y := tprovable_iff_provable.mpr hConclusion
  have hAB : T.internalize M ⊢ A 🡒 B := tprovable_iff_provable.mpr hp
  have ht' : T.internalize M ⊢ inst (foldTruth G) xs 🡒 inst Q y := by
    cl_prover [hA,hB,hAB]
  have hcode : Provable T (substNumerals (⌜ψ⌝ : M) ![xs,y]) := by
    rw [substNumerals_eq_subst]
    have hev : (fun i : Fin 2 => (𝕹 (![xs, y] i) : Term M ℒₒᵣ)) = ![𝕹 xs, 𝕹 y] := by
      funext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => have ej : j = 0 := Subsingleton.elim _ _; subst j; rfl
    rw [hev]
    have hq' : T.internalize M ⊢
        (⌜ψ⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst ![𝕹 xs, 𝕹 y] := by
      simpa [ψ, inst, typed_quote_rew_subst, Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail]
        using ht'
    exact tprovable_iff_provable.mp hq'
  have hr := (models_uniformReflectionSchema_iff T ψ).mp hψ ![xs,y] hcode
  have hfinal : (M ⊧/![xs] (foldTruth G)) → M ⊧/![y] Q := by
    simpa [ψ, LogicalConnective.Prop.arrow_eq] using hr
  exact hfinal ((eval_foldTruth G xs).mpr hTruth)

end TruthLib.RigidityArithmeticUpper
