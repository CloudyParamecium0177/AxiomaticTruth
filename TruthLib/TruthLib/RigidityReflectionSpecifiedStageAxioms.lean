import TruthLib.RigidityReflectionCraigCut
import TruthLib.RigidityReflectionSpecifiedStage

/-! Craig-style padding with an actual native specified stage certificate. This is a new honest numbering. The fixed native Σ₁ trace is lowered to a Δ₀ witness matrix by IΣ₁'s prenex theorem; the lowering is not claimed computationally extracted. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

noncomputable abbrev specifiedStageAxQuote (n : ℕ) : ℕ := (stageCodes n).1

noncomputable def specifiedStageTraceMatrix : ℬ[<, ℒₒᵣ].Semisentence 3 :=
  (ISigma1.exists_matrix_provable specifiedStageSigmaGraph.sigma_prop).choose

theorem specified_stage_sigma_iff_matrix {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (n c : M) :
    c = π₁ (specifiedStage n) ↔ ∃ t, M ⊧/![t,c,n] specifiedStageTraceMatrix.val := by
  have h := (ISigma1.exists_matrix_provable specifiedStageSigmaGraph.sigma_prop).choose_spec
  have hs := models_iff_of_provable_iff h M (![c,n] : Fin 2 → M)
  rw [Semiformula.eval_ex] at hs
  exact (specifiedStageSigma_exact c n).symm.trans hs

noncomputable def specifiedStageAxWitness : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “b p. ∃ n <⁺ b, ∃ c <⁺ b, ∃ t <⁺ b, ∃ w <⁺ b,
    !pair₄Def b n c t w ∧ !specifiedStageTraceMatrix.val t c n ∧ !universalMatrix.val w c p”

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem specifiedStageAxWitness_eval (b p : V) :
    (V ⊧/![b,p] specifiedStageAxWitness.val) ↔ ∃ n c t w : V,
     b = ⟪n,c,t,w⟫ ∧ (V ⊧/![t,c,n] specifiedStageTraceMatrix.val) ∧
        (V ⊧/![w,c,p] universalMatrix.val) := by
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
    (∃ b : ℕ, ℕ ⊧/![b,⌜σ⌝] specifiedStageAxWitness.val) ↔ ∃ r ∈ omega, σ = r := by
  constructor
  · rintro ⟨b,hb⟩
    rcases (specifiedStageAxWitness_eval _ _).mp hb with ⟨n,c,t,w,_,ht,hw⟩
    have hc := (specified_stage_sigma_iff_matrix n c).mpr ⟨t,ht⟩
    rw [specifiedStage_nat, pi₁_pair] at hc
    rcases (PA_checks_stage_prop n σ).mpr ((PACheck_iff_universalMatrix _ _).mpr
      ⟨w,hc ▸ hw⟩) with ⟨r,hr,e⟩
    exact ⟨r,(mem_omega r).mpr ⟨n,hr⟩,e⟩
  · rintro ⟨r,hr,e⟩
    obtain ⟨n,hn⟩ := (mem_omega r).mp hr
    obtain ⟨t,ht⟩ := (specified_stage_sigma_iff_matrix n (specifiedStageAxQuote n)).mp (by
      rw [specifiedStage_nat, pi₁_pair])
    obtain ⟨w,hw⟩ := (PACheck_iff_universalMatrix _ _).mp ((PA_checks_stage_prop n σ).mp ⟨r,hn,e⟩)
    exact ⟨_,(specifiedStageAxWitness_eval _ _).mpr ⟨n,specifiedStageAxQuote n,t,w,rfl,ht,hw⟩⟩

noncomputable def specifiedStageAxiomTheory : ArithmeticTheory :=
  { φ | ∃ (σ : ArithmeticSentence) (b : ℕ), ℕ ⊧/![b,⌜σ⌝] specifiedStageAxWitness.val ∧ φ = σ.padding b }

noncomputable def specifiedStageAxiomCh : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma “x. ∃ s < x, ∃ p < x, ∃ v < x,
    !qqVerumsGraph v s ∧ !qqAndDef x p v ∧ !specifiedStageAxWitness.val s p”)
  (.mkPi “x. ∃ s < x, ∃ p < x, ∃ v < x,
    (∀ v', !qqVerumsGraph v' s → v' = v) ∧ !qqAndDef x p v ∧ !specifiedStageAxWitness.val s p”)

def IsSpecifiedStageAxiom (x : V) : Prop :=
  ∃ b p : V, x = p ^⋏ qqVerums b ∧ V ⊧/![b,p] specifiedStageAxWitness.val

instance specifiedStageAxiom_defined : 𝚫ᴬ₁-Predicate[V] (IsSpecifiedStageAxiom : V → Prop) via specifiedStageAxiomCh := .mk <| by
  have h (v : Fin 1 → V) :
      (∃ b < v 0, ∃ p < v 0, qqVerums b < v 0 ∧ v 0 = p ^⋏ qqVerums b
        ∧ FirstOrder.Semiformula.Eval ![b,p] Empty.elim specifiedStageAxWitness.val) ↔
      IsSpecifiedStageAxiom (v 0) := by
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
    IsSpecifiedStageAxiom (⌜φ⌝ : ℕ) ↔ ∃ ρ ∈ specifiedStageAxiomTheory, φ = ρ := by
  constructor
  · rintro ⟨b,p,hφ,hb⟩
    rcases quote_eq_qqAnd_iff.mp hφ with ⟨φ₁,φ₂,hφ,hp,hs⟩
    have hφ₂ : φ₂ = FirstOrder.Semiformula.weight b := quote_eq_qqVerums hs.symm
    rcases (specifiedStageAxWitness_prop φ₁).mp ⟨b,hp ▸ hb⟩ with ⟨ρ,hρ,hρ'⟩
    refine ⟨ρ.padding b,⟨ρ,b,?_,rfl⟩,?_⟩
    · simpa [hp,hρ',Sentence.quote_def] using hb
    · rw [FirstOrder.Semiformula.rew_padding]
      simpa [FirstOrder.Semiformula.padding,FirstOrder.Semiformula.weight,hρ',hφ₂] using hφ
  · rintro ⟨ρ,⟨σ,b,hb,rfl⟩,rfl⟩
    exact ⟨b,⌜σ⌝,by simpa [Sentence.quote_def] using Sentence.quote_padding (V := ℕ) σ b,hb⟩

noncomputable instance : specifiedStageAxiomTheory.Δ₁ where
  ch := specifiedStageAxiomCh
  mem_iff φ := (specifiedStageAxiom_defined (V := ℕ)).iff.trans (isSpecifiedStageAxiom_quote φ)
  isDelta1 := Bounding.HierarchySymbol.Semiformula.ProvablyProperOn.arithmetic_ofProperOn.{0} _
    fun V _ _ ↦ (specifiedStageAxiom_defined (V := V)).proper

instance : specifiedStageAxiomTheory ⪯ omega := WeakerThan.ofAxm! <| by
  rintro σ ⟨ρ,b,hρ,rfl⟩
  have hh := (specifiedStageAxWitness_prop (ρ : Proposition ℒₒᵣ)).mp ⟨b,by simpa [Sentence.quote_def] using hρ⟩
  have ha : ρ ∈ omega := by simpa using hh
  exact mdp (C_of_E_mpr (Entailment.padding_iff ρ b)) (by_axm ha)

instance : omega ⪯ specifiedStageAxiomTheory := WeakerThan.ofAxm! <| by
  intro σ hσ
  have hh : ∃ r ∈ omega, (σ : Proposition ℒₒᵣ) = r := ⟨σ,hσ,rfl⟩
  obtain ⟨b,hb⟩ := (specifiedStageAxWitness_prop (σ : Proposition ℒₒᵣ)).mpr hh
  have ha : σ.padding b ∈ specifiedStageAxiomTheory := ⟨σ,b,by simpa [Sentence.quote_def] using hb,rfl⟩
  exact mdp (C_of_E_mp (Entailment.padding_iff σ b)) (by_axm ha)

end TruthLib.RigidityFullReflection
