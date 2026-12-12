import TruthLib.RigidityLiteralStageTrace
import TruthLib.RigidityCompactPAInstanceCheck
import TruthLib.RigidityReflectionNativePadding

/-! Parameterized coherent numbering. Its native stage certificate is concrete;
 the PA instance proof witness is supplied as explicit checked Δ₀ data. -/
namespace TruthLib.RigidityFullReflection.RigidityCompactStages
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

theorem memCompactOmega (p : ArithmeticSentence) : p ∈ compactOmega ↔ ∃ n, p ∈ compactStage n := Set.mem_iUnion

theorem PA_checks_compactStage_prop (n : ℕ) (σ : Proposition ℒₒᵣ) :
    (∃ r ∈ compactStage n, σ = r) ↔ Provable 𝗣𝗔 (Arithmetic.substNumeral (compactStageCodes n).1 ⌜σ⌝) := by
  have hc : (compactStageCodes n).1 = (⌜(compactStage n).Δ₁ch.sigma.val⌝ : ℕ) := rfl
  rw [hc]
  have he : Arithmetic.substNumeral (⌜(compactStage n).Δ₁ch.sigma.val⌝ : ℕ) (⌜σ⌝ : ℕ) =
      ⌜((compactStage n).Δ₁ch.sigma.val ⇜ fun _ =>
        (↑(⌜σ⌝ : ℕ) : Semiterm ℒₒᵣ Empty 0))⌝ := by
    simpa [Arithmetic.substNumeral, Arithmetic.substNumerals, Matrix.fun_eq_vec_one]
      using Arithmetic.substNumerals_app_quote (V := ℕ) (compactStage n).Δ₁ch.sigma.val ![⌜σ⌝]
  rw [he]
  have hm := (inferInstance : (compactStage n).Δ₁).mem_iff σ
  have ht := sigma_one_completeness_iff_param (T := 𝗣𝗔)
    (compactStage n).Δ₁ch.sigma.sigma_prop (e := ![⌜σ⌝])
  exact hm.symm.trans (by simpa using ht)

namespace LiteralAxioms
variable (A : NativePAInstanceCheck)

attribute [local irreducible] literalTracePacked

noncomputable def compactStageAxWitness : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “b p. ∃ n <⁺ b, ∃ c <⁺ b, ∃ t <⁺ b, ∃ w <⁺ b,
    !pair₄Def b n c t w ∧ !literalTracePacked.val t n c ∧ !A.matrix.val w c p”

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem compactStageAxWitness_eval (b p : V) :
    (V ⊧/![b,p] (compactStageAxWitness A).val) ↔ ∃ n c t w : V,
     b = ⟪n,c,t,w⟫ ∧ (V ⊧/![t,n,c] literalTracePacked.val) ∧
        (V ⊧/![w,c,p] A.matrix.val) := by
  simp [compactStageAxWitness, Semiformula.Evalb]
  constructor
  · rintro ⟨n,_,c,_,t,_,w,_,h,ht,hw⟩
    exact ⟨n,c,t,w,h,ht,hw⟩
  · rintro ⟨n,c,t,w,rfl,ht,hw⟩
    have h₁ := le_pair_right n (⟪c,t,w⟫ : V)
    have h₂ := le_pair_right c (⟪t,w⟫ : V)
    exact ⟨n, by simp, c, (le_pair_left c _).trans h₁,
      t, (le_pair_left t _).trans (h₂.trans h₁),
      w, (le_pair_right t w).trans (h₂.trans h₁), rfl, ht, hw⟩

theorem compactStageAxWitness_prop (σ : Proposition ℒₒᵣ) :
    (∃ b : ℕ, ℕ ⊧/![b,⌜σ⌝] (compactStageAxWitness A).val) ↔ ∃ r ∈ compactOmega, σ = r := by
  constructor
  · rintro ⟨b,hb⟩
    rcases (compactStageAxWitness_eval A _ _).mp hb with ⟨n,c,t,w,_,ht,hw⟩
    have hc := (literalTracePacked_exact n c).mp ⟨t,ht⟩
    rw [nativeCompactStage_nat, pi₁_pair] at hc
    rcases (PA_checks_compactStage_prop n σ).mpr ((A.exact _ _).mp ⟨w,hc ▸ hw⟩) with ⟨r,hr,e⟩
    exact ⟨r,(memCompactOmega r).mpr ⟨n,hr⟩,e⟩
  · rintro ⟨r,hr,e⟩
    obtain ⟨n,hn⟩ := (memCompactOmega r).mp hr
    let c := (compactStageCodes n).1
    obtain ⟨t,ht⟩ := (literalTracePacked_exact n c).mpr (by rw [nativeCompactStage_nat, pi₁_pair])
    obtain ⟨w,hw⟩ := (A.exact _ _).mpr ((PA_checks_compactStage_prop n σ).mp ⟨r,hn,e⟩)
    exact ⟨_,(compactStageAxWitness_eval A _ _).mpr ⟨n,c,t,w,rfl,ht,hw⟩⟩

noncomputable def compactStageAxiomTheory : ArithmeticTheory :=
  { φ | ∃ (σ : ArithmeticSentence) (b : ℕ), ℕ ⊧/![b,⌜σ⌝] (compactStageAxWitness A).val ∧ φ = σ.padding b }

noncomputable def compactStageAxiomCh : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma “x. ∃ s < x, ∃ p < x, ∃ v < x,
    !qqVerumsGraph v s ∧ !qqAndDef x p v ∧ !(compactStageAxWitness A).val s p”)
  (.mkPi “x. ∃ s < x, ∃ p < x, ∃ v < x,
    (∀ v', !qqVerumsGraph v' s → v' = v) ∧ !qqAndDef x p v ∧ !(compactStageAxWitness A).val s p”)

def IsCompactStageAxiom (x : V) : Prop :=
  ∃ b p : V, x = p ^⋏ qqVerums b ∧ V ⊧/![b,p] (compactStageAxWitness A).val

instance compactStageAxiom_defined : 𝚫ᴬ₁-Predicate[V] (IsCompactStageAxiom A : V → Prop) via (compactStageAxiomCh A) := .mk <| by
  have h (v : Fin 1 → V) :
      (∃ b < v 0, ∃ p < v 0, qqVerums b < v 0 ∧ v 0 = p ^⋏ qqVerums b
        ∧ FirstOrder.Semiformula.Eval ![b,p] Empty.elim (compactStageAxWitness A).val) ↔
      IsCompactStageAxiom A (v 0) := by
    constructor
    · rintro ⟨b,_,p,_,_,hb,hp⟩
      exact ⟨b,p,hb,hp⟩
    · rintro ⟨b,p,hb,hp⟩
      exact ⟨b,hb ▸ lt_of_le_of_lt (le_qqVerums b) (lt_K!_right _ _),p,
        hb ▸ lt_K!_left _ _, hb ▸ lt_K!_right _ _,hb,hp⟩
  constructor
  · intro v; simp [compactStageAxiomCh, h]
  · intro v; simp [compactStageAxiomCh, h]

theorem isCompactStageAxiom_quote (φ : Proposition ℒₒᵣ) :
    IsCompactStageAxiom A (⌜φ⌝ : ℕ) ↔ ∃ ρ ∈ (compactStageAxiomTheory A), φ = ρ := by
  constructor
  · rintro ⟨b,p,hφ,hb⟩
    rcases quote_eq_qqAnd_iff.mp hφ with ⟨φ₁,φ₂,hφ,hp,hs⟩
    have hφ₂ : φ₂ = FirstOrder.Semiformula.weight b := quote_eq_qqVerums hs.symm
    rcases (compactStageAxWitness_prop A φ₁).mp ⟨b,hp ▸ hb⟩ with ⟨ρ,hρ,hρ'⟩
    refine ⟨ρ.padding b,⟨ρ,b,?_,rfl⟩,?_⟩
    · simpa [hp,hρ',Sentence.quote_def] using hb
    · rw [FirstOrder.Semiformula.rew_padding]
      simpa [FirstOrder.Semiformula.padding,FirstOrder.Semiformula.weight,hρ',hφ₂] using hφ
  · rintro ⟨ρ,⟨σ,b,hb,rfl⟩,rfl⟩
    exact ⟨b,⌜σ⌝,by simpa [Sentence.quote_def] using Sentence.quote_padding (V := ℕ) σ b,hb⟩

noncomputable instance : (compactStageAxiomTheory A).Δ₁ where
  ch := compactStageAxiomCh A
  mem_iff φ := (compactStageAxiom_defined A (V := ℕ)).iff.trans (isCompactStageAxiom_quote A φ)
  isDelta1 := Bounding.HierarchySymbol.Semiformula.ProvablyProperOn.arithmetic_ofProperOn.{0} _
    fun V _ _ ↦ (compactStageAxiom_defined A (V := V)).proper

instance : (compactStageAxiomTheory A) ⪯ compactOmega := WeakerThan.ofAxm! <| by
  rintro σ ⟨ρ,b,hρ,rfl⟩
  have hh := (compactStageAxWitness_prop A (ρ : Proposition ℒₒᵣ)).mp ⟨b,by simpa [Sentence.quote_def] using hρ⟩
  have ha : ρ ∈ compactOmega := by simpa using hh
  exact mdp (C_of_E_mpr (Entailment.padding_iff ρ b)) (by_axm ha)

instance : compactOmega ⪯ (compactStageAxiomTheory A) := WeakerThan.ofAxm! <| by
  intro σ hσ
  have hh : ∃ r ∈ compactOmega, (σ : Proposition ℒₒᵣ) = r := ⟨σ,hσ,rfl⟩
  obtain ⟨b,hb⟩ := (compactStageAxWitness_prop A (σ : Proposition ℒₒᵣ)).mpr hh
  have ha : σ.padding b ∈ compactStageAxiomTheory A := ⟨σ,b,by simpa [Sentence.quote_def] using hb,rfl⟩
  exact mdp (C_of_E_mp (Entailment.padding_iff σ b)) (by_axm ha)


attribute [local irreducible] nativePaddingCertificate compactStageAxWitness

noncomputable def compactAxiomRow : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “C x. ∃ b < x, ∃ p < x, ∃ v < x, !qqAndDef x p v ∧
    !nativePaddingCertificate C b v ∧ !(compactStageAxWitness A) b p”

theorem compactAxiomRow_eval (C x : V) :
    (V ⊧/![C,x] (compactAxiomRow A).val) ↔
    ∃ b < x, ∃ p < x, ∃ v < x, x = p ^⋏ v ∧
      (V ⊧/![C,b,v] nativePaddingCertificate.val) ∧ (V ⊧/![b,p] (compactStageAxWitness A).val) := by
  simp [compactAxiomRow,Semiformula.Evalb,Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def]

theorem compactAxiomRow_exact (x : V) :
    (∃ C : V, V ⊧/![C,x] (compactAxiomRow A).val) ↔ IsCompactStageAxiom A x := by
  constructor
  · rintro ⟨C,h⟩
    obtain ⟨b,_,p,_,v,_,e,hc,hw⟩ := (compactAxiomRow_eval A _ _).mp h
    have hv := (nativePaddingCertificate_iff b v).mp ⟨C,hc⟩
    exact ⟨b,p,e.trans (congrArg (fun v' => p ^⋏ v') hv),hw⟩
  · rintro ⟨b,p,rfl,hw⟩
    obtain ⟨C,hc⟩ := nativePaddingCertificate_complete b
    exact ⟨C,(compactAxiomRow_eval A _ _).mpr ⟨b,(le_qqVerums b).trans_lt (lt_K!_right _ _),
      p,lt_K!_left _ _,qqVerums b,lt_K!_right _ _,rfl,hc,hw⟩⟩

#print axioms compactStageAxWitness_prop
#print axioms compactStageAxiom_defined
end LiteralAxioms
end TruthLib.RigidityFullReflection.RigidityCompactStages
