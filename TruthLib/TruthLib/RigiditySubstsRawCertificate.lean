import TruthLib.RigiditySubstsRawRecipe
import TruthLib.RigidityCompactNumeralTree

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TruthLib.RigidityCompactLiteral

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem Macro.modelRaw_quote (f : Macro k) (s p : ArithmeticSemisentence 1) :
    f.modelRaw (⌜s⌝ : V) ⌜p⌝ = (⌜f.eval s p⌝ : V) := by
  induction f with
  | const f => simp [Macro.modelRaw,Macro.eval,Sentence.quote_eq_encode]
  | sigma | pi => rfl
  | subst f v ih =>
    simp only [Macro.modelRaw,Macro.eval,ih,Semisentence.quote_substs,macro_matrix_cast,
      Semiterm.empty_quote_eq_encode,natCast_nat]
  | neg f ih =>
    rw [Macro.modelRaw,Macro.eval,ih]
    simp [Sentence.quote_def,Semiformula.quote_def,LogicalConnective.HomClass.map_neg]
  | conj f g hf hg | disj f g hf hg => simp [Macro.modelRaw,Macro.eval,hf,hg]
  | all f ih | exs f ih => simp [Macro.modelRaw,Macro.eval,ih]
end

private abbrev triv : ArithmeticSemisentence 1 := ⊤
attribute [local irreducible] substsGraphRecipe Macro.compactBoundedGraph quoteGraph

/-- A common witness bound for the literal pinned substitution graph. -/
noncomputable def substsGraphCodeBounded : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “K z. ∃ r < K, !(quoteGraph triv) r ∧ !substsGraphRecipe.compactBoundedGraph K z r r”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem substsGraphCodeBounded_eval (K z : V) :
    (V ⊧/![K,z] substsGraphCodeBounded.val) ↔
    (⌜triv⌝ : V) < K ∧
      V ⊧/![K,z,⌜triv⌝,⌜triv⌝] substsGraphRecipe.compactBoundedGraph.val := by
  simp [substsGraphCodeBounded,Semiformula.Evalb,quoteGraph_exact,
    Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]

theorem substsGraphCodeBounded_mono {K L z : V} (hle : K ≤ L)
    (h : V ⊧/![K,z] substsGraphCodeBounded.val) :
    V ⊧/![L,z] substsGraphCodeBounded.val := by
  obtain ⟨h,r⟩ := (substsGraphCodeBounded_eval K z).mp h
  refine (substsGraphCodeBounded_eval L z).mpr ⟨h.trans_le hle,?_⟩
  apply (substsGraphRecipe.compactBoundedGraph_exact _ _ _ _).mpr
  exact substsGraphRecipe.boundedGraph_mono hle
    ((substsGraphRecipe.compactBoundedGraph_exact _ _ _ _).mp r)

theorem substsGraphCodeBounded_exact (z : V) :
    (∃ K : V, V ⊧/![K,z] substsGraphCodeBounded.val) ↔
      z = (⌜(substsGraph ℒₒᵣ).val⌝ : V) := by
  have hr : IsSemiformula ℒₒᵣ 1 (⌜triv⌝ : V) := by
    simp
  have e : substsGraphRecipe.modelRaw (⌜triv⌝ : V) ⌜triv⌝ =
      (⌜(substsGraph ℒₒᵣ).val⌝ : V) := by
    rw [substsGraphRecipe.modelRaw_quote,substsGraphRecipe_exact]
  rw [← e, ← substsGraphRecipe.boundedGraph_exact z _ _ hr hr]
  constructor
  · rintro ⟨K,h⟩
    exact ⟨K,(substsGraphRecipe.compactBoundedGraph_exact _ _ _ _).mp
      ((substsGraphCodeBounded_eval _ _).mp h).2⟩
  · rintro ⟨K,h⟩
    let L := max K (⌜triv⌝ : V) + 1
    have hK : K ≤ L := (le_max_left ..).trans (lt_add_one _).le
    have hr : (⌜triv⌝ : V) < L := (le_max_right ..).trans_lt (lt_add_one _)
    exact ⟨L,(substsGraphCodeBounded_eval L z).mpr ⟨hr,
      (substsGraphRecipe.compactBoundedGraph_exact _ _ _ _).mpr
        (substsGraphRecipe.boundedGraph_mono hK h)⟩⟩

attribute [local irreducible] substsGraphCodeBounded nativeNumeralCertificate

/-- The actual fourth SSNums literal, kept as a certificate for its
original unary numeral syntax code, not as a newly written numeral. -/
noncomputable def substsGraphNumeralCodeBounded : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “K y. ∃ q < K, ∃ C < K, !substsGraphCodeBounded K q ∧ !nativeNumeralCertificate C q y”

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private theorem substsGraphNumeralCodeBounded_eval (K y : V) :
    (V ⊧/![K,y] substsGraphNumeralCodeBounded.val) ↔
    ∃ q < K, ∃ C < K, (V ⊧/![K,q] substsGraphCodeBounded.val) ∧
      V ⊧/![C,q,y] nativeNumeralCertificate.val := by
  simp [substsGraphNumeralCodeBounded,Semiformula.Evalb,Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def]

theorem substsGraphNumeralCodeBounded_mono {K L y : V} (h : K ≤ L)
    (hK : V ⊧/![K,y] substsGraphNumeralCodeBounded.val) :
    V ⊧/![L,y] substsGraphNumeralCodeBounded.val := by
  obtain ⟨q,hq,C,hC,hQ,hR⟩ := (substsGraphNumeralCodeBounded_eval K y).mp hK
  exact (substsGraphNumeralCodeBounded_eval L y).mpr
    ⟨q,hq.trans_le h,C,hC.trans_le h,substsGraphCodeBounded_mono h hQ,hR⟩

theorem substsGraphNumeralCodeBounded_exact (y : V) :
    (∃ K : V, V ⊧/![K,y] substsGraphNumeralCodeBounded.val) ↔
      y = (⌜(↑(⌜(substsGraph ℒₒᵣ).val⌝ : ℕ) : ClosedSemiterm ℒₒᵣ m)⌝ : V) := by
  have he : (numeral (⌜(substsGraph ℒₒᵣ).val⌝ : V)) =
      (⌜(↑(⌜(substsGraph ℒₒᵣ).val⌝ : ℕ) : ClosedSemiterm ℒₒᵣ m)⌝ : V) := by
    simpa [CodePlan.value,CodeTree.plan_value,formulaTree_value] using
      (CodePlan.numeral_quote (V := V) (m := m) (substsGraph ℒₒᵣ).val)
  rw [← he]
  constructor
  · rintro ⟨K,hK⟩
    obtain ⟨q,_,C,_,hq,hC⟩ := (substsGraphNumeralCodeBounded_eval K y).mp hK
    rw [← (substsGraphCodeBounded_exact q).mp ⟨K,hq⟩]
    exact (nativeNumeralCertificate_iff q y).mp ⟨C,hC⟩
  · rintro rfl
    let q : V := ⌜(substsGraph ℒₒᵣ).val⌝
    obtain ⟨K,hK⟩ := (substsGraphCodeBounded_exact q).mpr rfl
    obtain ⟨C,hC⟩ := nativeNumeralCertificate_complete q
    let L := max K (max q C) + 1
    have hQC : max q C < L := (le_max_right ..).trans_lt (lt_add_one _)
    have hKL : K ≤ L := (le_max_left ..).trans (lt_add_one _).le
    exact ⟨L,(substsGraphNumeralCodeBounded_eval L _).mpr
      ⟨q,(le_max_left ..).trans_lt hQC,C,(le_max_right ..).trans_lt hQC,
        substsGraphCodeBounded_mono hKL hK,hC⟩⟩

#print axioms substsGraphNumeralCodeBounded_exact
#print axioms substsGraphCodeBounded_exact
end
end TruthLib.RigidityFullReflection
