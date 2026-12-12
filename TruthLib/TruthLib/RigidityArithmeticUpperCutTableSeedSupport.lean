import TruthLib.RigidityArithmeticUpperCutTableSeedLos
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open SatBlock InternalPrefix.Merge.Normalize
open TruthLib.RigidityFullReflection

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
set_option maxHeartbeats 150000
set_option maxRecDepth 1600
set_option linter.style.haveILetI false
open Filter
local notation "𝒰" => hyperfilter ℕ
attribute [local instance] seedRawStr seedRawEq seedOps
attribute [local instance] seed_pa

/-- The universal condition on a single *internal* finite support is
first order in the expanded language. -/
noncomputable def seedSupport : Semisentence FixedSatLanguage 1 :=
  ∀¹ ((FirstOrder.Semiformula.lMap fixedSatInclusion bitDef.val)/[#0,#1] 🡒 seedAtom/[#0])

theorem seedSupport_iff (Q : M → M → Prop) (f : M) :
    letI := fixedSatStructure Q
    seedSupport.Evalb ![f] ↔ ∀ q ∈ f, Q q 0 := by
  letI := fixedSatStructure Q
  have hh := fixedSatStructure_reduct Q
  simp [seedSupport,FirstOrder.Semiformula.Evalb,eval_lift fixedSatInclusion hh,
    FirstOrder.Semiformula.eval_substs,bit_defined.iff,Matrix.comp_vecCons'',
    LogicalConnective.Prop.arrow_eq]
  rfl

theorem seed_product_locallyCoded :
    LocallyCoded (fun p : SeedExt M => seedQ p 0) := by
  let Q := seedQ (M:=M)
  letI := fixedSatStructure Q
  letI := fixedSatStructure_oring Q
  let lt : Semisentence FixedSatLanguage 2 := FirstOrder.Semiformula.lMap fixedSatInclusion “x y. x < y”
  let bit : Semisentence FixedSatLanguage 2 := FirstOrder.Semiformula.lMap fixedSatInclusion “x y. x ∈ y”
  have hh := fixedSatStructure_reduct Q
  apply locallyCoded_of_inductionScheme seedAtom lt bit (seedAtom_iff Q) ?_ ?_ seed_expanded_induction
  · intro i j
    simp [lt,FirstOrder.Semiformula.Evalb,eval_lift fixedSatInclusion hh]
  · intro i j
    simp [bit,FirstOrder.Semiformula.Evalb,eval_lift fixedSatInclusion hh]

theorem seed_product_sentential (p : SeedExt M) (hp : seedQ p 0) : (ℒₒᵣ).IsSentence p := by
  obtain ⟨v,rfl⟩ := seed_surjective p
  have h := seed_los_arith (Arithmetic.Bootstrapping.isSentence ℒₒᵣ).sigma.val ![v]
  have ht := ((seed_los_Q v).mp hp).mono fun _ ha => ha.1
  simpa [FirstOrder.Semiformula.Evalb] using h.mpr
    (by simpa [FirstOrder.Semiformula.Evalb] using ht)

noncomputable def seedClash (T : ArithmeticTheory) [T.Δ₁] : Sentence FixedSatLanguage :=
  ∃¹ (seedSupport ⋏ FirstOrder.Semiformula.lMap fixedSatInclusion (finiteRelativeFalse T))

theorem seedClash_iff (T : ArithmeticTheory) [T.Δ₁] (Q : M → M → Prop) :
    letI := fixedSatStructure Q
    (seedClash T).Evalb (![] : Fin 0 → M) ↔
      ∃ f : M, (∀ q ∈ f, Q q 0) ∧ RelativeProvable T (fun p => p ∈ f) (^⊥ : M) := by
  letI := fixedSatStructure Q
  change (∃ f : M, seedSupport.Evalb ![f] ∧
      (FirstOrder.Semiformula.lMap fixedSatInclusion (finiteRelativeFalse T)).Eval ![f] Empty.elim) ↔ _
  apply exists_congr
  intro f
  exact and_congr (seedSupport_iff Q f) ((eval_lift fixedSatInclusion (fixedSatStructure_reduct Q)
    (finiteRelativeFalse T) ![f]).trans (finiteRelativeFalse_iff T f))

theorem seed_product_consistent (hΩ : M↓[ℒₒᵣ] ⊧* omega) (n : ℕ) :
    RelativeConsistent (compactStage n) (fun p : SeedExt M => seedQ p 0) := by
  intro hp
  have h := seed_los (seedClash (compactStage n)) (![] : Fin 0 → ℕ → M)
  simp only [Matrix.empty_eq] at h
  have h' := (relativeProvable_iff_finite (compactStage n) (seed_product_locallyCoded (M:=M)) _).mp hp
  obtain ⟨k,hk⟩ := (h.mp ((seedClash_iff (compactStage n) (seedQ (M:=M))).mpr h')).exists
  have h'' := (seedClash_iff (compactStage n) (seedRelation (M:=M) k)).mp hk
  exact seed_consistent hΩ n k
    ((relativeProvable_iff_finite (compactStage n) (seed_locallyCoded k) _).mpr h'')

end TruthLib.RigidityArithmeticUpper.CutLanguage
