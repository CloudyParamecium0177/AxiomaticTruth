import TruthLib.RigidityReflectionCraigCut
import TruthLib.RigidityReflectionNativeStageTrace

/-! Parameterized coherent numbering. Its native stage certificate is concrete;
 the PA instance proof witness is supplied as explicit checked Δ₀ data. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

structure NativePAInstanceCheck where
  matrix : 𝚺ᴬ₀.Semisentence 3
  exact {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (c p : V) :
    (∃ w, V ⊧/![w,c,p] matrix.val) ↔ Provable 𝗣𝗔 (Arithmetic.substNumeral c p)

namespace NativePAInstanceCheck
variable (A : NativePAInstanceCheck)

attribute [local irreducible] nativeStageTracePacked

noncomputable def specifiedStageAxWitness : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “b p. ∃ n <⁺ b, ∃ c <⁺ b, ∃ t <⁺ b, ∃ w <⁺ b,
    !pair₄Def b n c t w ∧ !nativeStageTracePacked.val t n c ∧ !A.matrix.val w c p”

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem specifiedStageAxWitness_eval (b p : V) :
    (V ⊧/![b,p] (specifiedStageAxWitness A).val) ↔ ∃ n c t w : V,
     b = ⟪n,c,t,w⟫ ∧ (V ⊧/![t,n,c] nativeStageTracePacked.val) ∧
        (V ⊧/![w,c,p] A.matrix.val) := by
  simp [specifiedStageAxWitness, Semiformula.Evalb]
  constructor
  · rintro ⟨n,_,c,_,t,_,w,_,h,ht,hw⟩
    exact ⟨n,c,t,w,h,ht,hw⟩
  · rintro ⟨n,c,t,w,rfl,ht,hw⟩
    have h₁ := le_pair_right n (⟪c,t,w⟫ : V)
    have h₂ := le_pair_right c (⟪t,w⟫ : V)
    exact ⟨n, by simp, c, (le_pair_left c _).trans h₁,
      t, (le_pair_left t _).trans (h₂.trans h₁),
      w, (le_pair_right t w).trans (h₂.trans h₁), rfl, ht, hw⟩

theorem specifiedStageAxWitness_prop (σ : Proposition ℒₒᵣ) :
    (∃ b : ℕ, ℕ ⊧/![b,⌜σ⌝] (specifiedStageAxWitness A).val) ↔ ∃ r ∈ omega, σ = r := by
  constructor
  · rintro ⟨b,hb⟩
    rcases (specifiedStageAxWitness_eval A _ _).mp hb with ⟨n,c,t,w,_,ht,hw⟩
    have hc := (nativeStageTracePacked_exact n c).mp ⟨t,ht⟩
    rw [specifiedStage_nat, pi₁_pair] at hc
    rcases (PA_checks_stage_prop n σ).mpr ((A.exact _ _).mp ⟨w,hc ▸ hw⟩) with ⟨r,hr,e⟩
    exact ⟨r,(mem_omega r).mpr ⟨n,hr⟩,e⟩
  · rintro ⟨r,hr,e⟩
    obtain ⟨n,hn⟩ := (mem_omega r).mp hr
    let c := (stageCodes n).1
    obtain ⟨t,ht⟩ := (nativeStageTracePacked_exact n c).mpr (by rw [specifiedStage_nat, pi₁_pair])
    obtain ⟨w,hw⟩ := (A.exact _ _).mpr ((PA_checks_stage_prop n σ).mp ⟨r,hn,e⟩)
    exact ⟨_,(specifiedStageAxWitness_eval A _ _).mpr ⟨n,c,t,w,rfl,ht,hw⟩⟩

noncomputable def specifiedStageAxiomTheory : ArithmeticTheory :=
  { φ | ∃ (σ : ArithmeticSentence) (b : ℕ), ℕ ⊧/![b,⌜σ⌝] (specifiedStageAxWitness A).val ∧ φ = σ.padding b }

noncomputable def specifiedStageAxiomCh : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma “x. ∃ s < x, ∃ p < x, ∃ v < x,
    !qqVerumsGraph v s ∧ !qqAndDef x p v ∧ !(specifiedStageAxWitness A).val s p”)
  (.mkPi “x. ∃ s < x, ∃ p < x, ∃ v < x,
    (∀ v', !qqVerumsGraph v' s → v' = v) ∧ !qqAndDef x p v ∧ !(specifiedStageAxWitness A).val s p”)

def IsSpecifiedStageAxiom (x : V) : Prop :=
  ∃ b p : V, x = p ^⋏ qqVerums b ∧ V ⊧/![b,p] (specifiedStageAxWitness A).val

instance specifiedStageAxiom_defined : 𝚫ᴬ₁-Predicate[V] (IsSpecifiedStageAxiom A : V → Prop) via (specifiedStageAxiomCh A) := .mk <| by
  have h (v : Fin 1 → V) :
      (∃ b < v 0, ∃ p < v 0, qqVerums b < v 0 ∧ v 0 = p ^⋏ qqVerums b
        ∧ FirstOrder.Semiformula.Eval ![b,p] Empty.elim (specifiedStageAxWitness A).val) ↔
      IsSpecifiedStageAxiom A (v 0) := by
    constructor
    · rintro ⟨b,_,p,_,_,hb,hp⟩
      exact ⟨b,p,hb,hp⟩
    · rintro ⟨b,p,hb,hp⟩
      exact ⟨b,hb ▸ lt_of_le_of_lt (le_qqVerums b) (lt_K!_right _ _),p,
        hb ▸ lt_K!_left _ _, hb ▸ lt_K!_right _ _,hb,hp⟩
  constructor
  · intro v; simp [specifiedStageAxiomCh, h]
  · intro v; simp [specifiedStageAxiomCh, h]

theorem isSpecifiedStageAxiom_quote (φ : Proposition ℒₒᵣ) :
    IsSpecifiedStageAxiom A (⌜φ⌝ : ℕ) ↔ ∃ ρ ∈ (specifiedStageAxiomTheory A), φ = ρ := by
  constructor
  · rintro ⟨b,p,hφ,hb⟩
    rcases quote_eq_qqAnd_iff.mp hφ with ⟨φ₁,φ₂,hφ,hp,hs⟩
    have hφ₂ : φ₂ = FirstOrder.Semiformula.weight b := quote_eq_qqVerums hs.symm
    rcases (specifiedStageAxWitness_prop A φ₁).mp ⟨b,hp ▸ hb⟩ with ⟨ρ,hρ,hρ'⟩
    refine ⟨ρ.padding b,⟨ρ,b,?_,rfl⟩,?_⟩
    · simpa [hp,hρ',Sentence.quote_def] using hb
    · rw [FirstOrder.Semiformula.rew_padding]
      simpa [FirstOrder.Semiformula.padding,FirstOrder.Semiformula.weight,hρ',hφ₂] using hφ
  · rintro ⟨ρ,⟨σ,b,hb,rfl⟩,rfl⟩
    exact ⟨b,⌜σ⌝,by simpa [Sentence.quote_def] using Sentence.quote_padding (V := ℕ) σ b,hb⟩

noncomputable instance : (specifiedStageAxiomTheory A).Δ₁ where
  ch := specifiedStageAxiomCh A
  mem_iff φ := (specifiedStageAxiom_defined A (V := ℕ)).iff.trans (isSpecifiedStageAxiom_quote A φ)
  isDelta1 := Bounding.HierarchySymbol.Semiformula.ProvablyProperOn.arithmetic_ofProperOn.{0} _
    fun V _ _ ↦ (specifiedStageAxiom_defined A (V := V)).proper

instance : (specifiedStageAxiomTheory A) ⪯ omega := WeakerThan.ofAxm! <| by
  rintro σ ⟨ρ,b,hρ,rfl⟩
  have hh := (specifiedStageAxWitness_prop A (ρ : Proposition ℒₒᵣ)).mp ⟨b,by simpa [Sentence.quote_def] using hρ⟩
  have ha : ρ ∈ omega := by simpa using hh
  exact mdp (C_of_E_mpr (Entailment.padding_iff ρ b)) (by_axm ha)

instance : omega ⪯ (specifiedStageAxiomTheory A) := WeakerThan.ofAxm! <| by
  intro σ hσ
  have hh : ∃ r ∈ omega, (σ : Proposition ℒₒᵣ) = r := ⟨σ,hσ,rfl⟩
  obtain ⟨b,hb⟩ := (specifiedStageAxWitness_prop A (σ : Proposition ℒₒᵣ)).mpr hh
  have ha : σ.padding b ∈ specifiedStageAxiomTheory A := ⟨σ,b,by simpa [Sentence.quote_def] using hb,rfl⟩
  exact mdp (C_of_E_mp (Entailment.padding_iff σ b)) (by_axm ha)

#print axioms specifiedStageAxWitness_prop
#print axioms specifiedStageAxiom_defined
end NativePAInstanceCheck
end TruthLib.RigidityFullReflection
