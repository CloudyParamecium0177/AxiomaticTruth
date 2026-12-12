import Foundation.FirstOrder.Arithmetic.Definability.Absoluteness
import AlphaCentauri.Reflection.Definability.UniformReflectionCode
import TruthLib.Incompleteness

/-! The unrestricted, externally standard progression of arithmetical
uniform reflection. This is not an internal iteration theorem and does
not assert that CT₀ is arithmetically conservative over the union. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

private abbrev full {k : ℕ} (_ : ArithmeticSemisentence k) : Prop := True

private def truthCond : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma “x. ⊤”) (.mkPi “x. ⊤”)

@[instance_reducible] private noncomputable def fullDelta (T : ArithmeticTheory) [T.Δ₁] :
    Theory.Δ₁ (𝗥𝗙𝗡[full] T) :=
  Theory.uniformReflectionOn.delta1_of T (cond := truthCond)
    (S := fun _ _ _ _ => True)
    (fun _ _ _ => .mk (by constructor <;> intro v <;> simp [truthCond]))
    (fun _ _ => Iff.rfl)

noncomputable def stageData : ℕ → Σ' T : ArithmeticTheory, T.Δ₁
  | 0 => ⟨𝗣𝗔, inferInstance⟩
  | n+1 => match stageData n with
    | ⟨U,hU⟩ =>
      letI := hU
      letI := fullDelta U
      ⟨U ∪ 𝗥𝗙𝗡[full] U, inferInstance⟩

noncomputable def stage (n : ℕ) : ArithmeticTheory := (stageData n).1
@[instance_reducible] noncomputable instance (n : ℕ) : (stage n).Δ₁ := (stageData n).2

@[simp] theorem stage_zero : stage 0 = 𝗣𝗔 := rfl
theorem stage_succ (n : ℕ) : stage (n+1) = stage n ∪ 𝗥𝗙𝗡[full] (stage n) := by
  show (stageData (n+1)).1 = _
  cases h : stageData n with
  | mk U hU => simp [stageData, stage, h]

theorem stage_mono : Monotone stage :=
  monotone_nat_of_le_succ fun n => (stage_succ n).symm ▸ Set.subset_union_left

noncomputable def omega : ArithmeticTheory := ⋃ n : ℕ, stage n

theorem mem_omega (p : ArithmeticSentence) : p ∈ omega ↔ ∃ n : ℕ, p ∈ stage n :=
  Set.mem_iUnion

theorem PA_subset_omega : 𝗣𝗔 ⊆ omega :=
  fun p hp => (mem_omega p).mpr ⟨0, by simpa using hp⟩

private theorem finite_stage {S : ArithmeticTheory} (hf : S.Finite)
    (hs : S ⊆ omega) : ∃ n : ℕ, S ⊆ stage n := by
  induction S, hf using Set.Finite.induction_on with
  | empty => exact ⟨0, Set.empty_subset _⟩
  | @insert s S hs' hfin ih =>
    obtain ⟨n, hn⟩ := ih (Set.insert_subset_iff.mp hs).2
    obtain ⟨m, hm⟩ := (mem_omega s).mp (hs (Set.mem_insert s S))
    refine ⟨max n m, Set.insert_subset ?_ ?_⟩
    · exact stage_mono (le_max_right n m) hm
    · exact Set.Subset.trans hn (stage_mono (le_max_left n m))

theorem proves_omega_iff (p : ArithmeticSentence) :
    omega ⊢ p ↔ ∃ n : ℕ, stage n ⊢ p := by
  constructor
  · intro h
    obtain ⟨S,hS,hfin,hp⟩ := Compact.finite_provable h
    obtain ⟨n, hn⟩ := finite_stage ((Set.adjunctiveSet_finite_iff S).mp hfin) hS
    exact ⟨n, wk hn hp⟩
  · rintro ⟨n,hn⟩
    exact wk (show stage n ⊆ omega from fun q hq => (mem_omega q).mpr ⟨n,hq⟩) hn


private theorem models_reflection (T : ArithmeticTheory) [T.Δ₁]
    (hm : ℕ↓[ℒₒᵣ] ⊧* T) {k : ℕ} (φ : ArithmeticSemisentence k) :
    ℕ↓[ℒₒᵣ] ⊧ T.uniformReflectionSchema φ := by
  rw [models_iff, models_uniformReflectionSchema_iff]
  intro v hp
  have eq : Bootstrapping.Arithmetic.substNumerals (⌜φ⌝ : ℕ) v =
      ⌜(Rew.subst fun i => (↑(v i) : Semiterm ℒₒᵣ Empty 0)) ▹ φ⌝ := by
    simpa using
      Bootstrapping.Arithmetic.substNumerals_app_quote (V := ℕ) φ v
  rw [eq] at hp
  have hp' : T ⊢ (Rew.subst fun i => (↑(v i) : Semiterm ℒₒᵣ Empty 0)) ▹ φ := by
    simpa using hp
  exact nat_modelsWithParam_iff_models_substs.mpr (models_of_provable hm hp')

theorem models_stage : ∀ n : ℕ, ℕ↓[ℒₒᵣ] ⊧* stage n
  | 0 => inferInstanceAs (ℕ↓[ℒₒᵣ] ⊧* 𝗣𝗔)
  | n+1 => by
    rw [stage_succ]
    apply models_theory_iff.mpr
    intro σ hσ
    rcases hσ with hσ | ⟨k,φ,_,rfl⟩
    · exact (models_theory_iff.mp (models_stage n)) σ hσ
    · exact models_reflection (stage n) (models_stage n) φ

theorem models_omega : ℕ↓[ℒₒᵣ] ⊧* omega := by
  apply models_theory_iff.mpr
  intro σ hσ
  obtain ⟨n,hn⟩ := (mem_omega σ).mp hσ
  exact (models_theory_iff.mp (models_stage n)) σ hn

end TruthLib.RigidityFullReflection
