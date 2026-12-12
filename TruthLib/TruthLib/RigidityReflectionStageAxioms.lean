import TruthLib.RigidityReflectionCraigCut

/-! Craig-style padding with an explicit original stage-bearing axiom certificate. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

noncomputable abbrev stageAxQuote (n : ℕ) : ℕ := (stageCodes n).1

noncomputable def stageAxWitness : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “b p. ∃ n <⁺ b, ∃ c <⁺ b, ∃ t <⁺ b, ∃ w <⁺ b,
    !pair₄Def b n c t w ∧ !(deltaZeroGraph stageAxQuote) n c t ∧ !universalMatrix.val w c p”

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem stageAxWitness_eval (b p : V) :
    (V ⊧/![b,p] stageAxWitness.val) ↔ ∃ n c t w : V,
     b = ⟪n,c,t,w⟫ ∧ (V ⊧/![n,c,t] (deltaZeroGraph stageAxQuote).val) ∧
        (V ⊧/![w,c,p] universalMatrix.val) := by
  simp [stageAxWitness, Semiformula.Evalb]
  constructor
  · rintro ⟨n,_,c,_,t,_,w,_,h,ht,hw⟩
    exact ⟨n,c,t,w,h,ht,hw⟩
  · rintro ⟨n,c,t,w,rfl,ht,hw⟩
    have h₁ := le_pair_right n (⟪c,t,w⟫ : V)
    have h₂ := le_pair_right c (⟪t,w⟫ : V)
    exact ⟨n, by simp, c, (le_pair_left c _).trans h₁,
      t, (le_pair_left t _).trans (h₂.trans h₁),
      w, (le_pair_right t w).trans (h₂.trans h₁), rfl, ht, hw⟩

theorem stageAxWitness_prop (σ : Proposition ℒₒᵣ) :
    (∃ b : ℕ, ℕ ⊧/![b,⌜σ⌝] stageAxWitness.val) ↔ ∃ r ∈ omega, σ = r := by
  constructor
  · rintro ⟨b,hb⟩
    rcases (stageAxWitness_eval _ _).mp hb with ⟨n,c,t,w,_,ht,hw⟩
    have hc := (deltaZeroGraph_spec (Computable.fst.comp stageCodes_computable) n c).mpr ⟨t,ht⟩
    rcases (PA_checks_stage_prop n σ).mpr ((PACheck_iff_universalMatrix _ _).mpr
      ⟨w,hc ▸ hw⟩) with ⟨r,hr,e⟩
    exact ⟨r,(mem_omega r).mpr ⟨n,hr⟩,e⟩
  · rintro ⟨r,hr,e⟩
    obtain ⟨n,hn⟩ := (mem_omega r).mp hr
    obtain ⟨t,ht⟩ := (deltaZeroGraph_spec (Computable.fst.comp stageCodes_computable)
      n (stageAxQuote n)).mp rfl
    obtain ⟨w,hw⟩ := (PACheck_iff_universalMatrix _ _).mp ((PA_checks_stage_prop n σ).mp ⟨r,hn,e⟩)
    exact ⟨_,(stageAxWitness_eval _ _).mpr ⟨n,stageAxQuote n,t,w,rfl,ht,hw⟩⟩

noncomputable def stageAxiomTheory : ArithmeticTheory :=
  { φ | ∃ (σ : ArithmeticSentence) (b : ℕ), ℕ ⊧/![b,⌜σ⌝] stageAxWitness.val ∧ φ = σ.padding b }

noncomputable def stageAxiomCh : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma “x. ∃ s < x, ∃ p < x, ∃ v < x,
    !qqVerumsGraph v s ∧ !qqAndDef x p v ∧ !stageAxWitness.val s p”)
  (.mkPi “x. ∃ s < x, ∃ p < x, ∃ v < x,
    (∀ v', !qqVerumsGraph v' s → v' = v) ∧ !qqAndDef x p v ∧ !stageAxWitness.val s p”)

def IsStageAxiom (x : V) : Prop :=
  ∃ b p : V, x = p ^⋏ qqVerums b ∧ V ⊧/![b,p] stageAxWitness.val

instance stageAxiom_defined : 𝚫ᴬ₁-Predicate[V] (IsStageAxiom : V → Prop) via stageAxiomCh := .mk <| by
  have h (v : Fin 1 → V) :
      (∃ b < v 0, ∃ p < v 0, qqVerums b < v 0 ∧ v 0 = p ^⋏ qqVerums b
        ∧ FirstOrder.Semiformula.Eval ![b,p] Empty.elim stageAxWitness.val) ↔
      IsStageAxiom (v 0) := by
    constructor
    · rintro ⟨b,_,p,_,_,hb,hp⟩
      exact ⟨b,p,hb,hp⟩
    · rintro ⟨b,p,hb,hp⟩
      exact ⟨b,hb ▸ lt_of_le_of_lt (le_qqVerums b) (lt_K!_right _ _),p,
        hb ▸ lt_K!_left _ _, hb ▸ lt_K!_right _ _,hb,hp⟩
  constructor
  · intro v; simp [stageAxiomCh, h]
  · intro v; simp [stageAxiomCh, h]

theorem isStageAxiom_quote (φ : Proposition ℒₒᵣ) :
    IsStageAxiom (⌜φ⌝ : ℕ) ↔ ∃ ρ ∈ stageAxiomTheory, φ = ρ := by
  constructor
  · rintro ⟨b,p,hφ,hb⟩
    rcases quote_eq_qqAnd_iff.mp hφ with ⟨φ₁,φ₂,hφ,hp,hs⟩
    have hφ₂ : φ₂ = FirstOrder.Semiformula.weight b := quote_eq_qqVerums hs.symm
    rcases (stageAxWitness_prop φ₁).mp ⟨b,hp ▸ hb⟩ with ⟨ρ,hρ,hρ'⟩
    refine ⟨ρ.padding b,⟨ρ,b,?_,rfl⟩,?_⟩
    · simpa [hp,hρ',Sentence.quote_def] using hb
    · rw [FirstOrder.Semiformula.rew_padding]
      simpa [FirstOrder.Semiformula.padding,FirstOrder.Semiformula.weight,hρ',hφ₂] using hφ
  · rintro ⟨ρ,⟨σ,b,hb,rfl⟩,rfl⟩
    exact ⟨b,⌜σ⌝,by simpa [Sentence.quote_def] using Sentence.quote_padding (V := ℕ) σ b,hb⟩

noncomputable instance : stageAxiomTheory.Δ₁ where
  ch := stageAxiomCh
  mem_iff φ := (stageAxiom_defined (V := ℕ)).iff.trans (isStageAxiom_quote φ)
  isDelta1 := Bounding.HierarchySymbol.Semiformula.ProvablyProperOn.arithmetic_ofProperOn.{0} _
    fun V _ _ ↦ (stageAxiom_defined (V := V)).proper

instance : stageAxiomTheory ⪯ omega := WeakerThan.ofAxm! <| by
  rintro σ ⟨ρ,b,hρ,rfl⟩
  have hh := (stageAxWitness_prop (ρ : Proposition ℒₒᵣ)).mp ⟨b,by simpa [Sentence.quote_def] using hρ⟩
  have ha : ρ ∈ omega := by simpa using hh
  exact mdp (C_of_E_mpr (Entailment.padding_iff ρ b)) (by_axm ha)

instance : omega ⪯ stageAxiomTheory := WeakerThan.ofAxm! <| by
  intro σ hσ
  have hh : ∃ r ∈ omega, (σ : Proposition ℒₒᵣ) = r := ⟨σ,hσ,rfl⟩
  obtain ⟨b,hb⟩ := (stageAxWitness_prop (σ : Proposition ℒₒᵣ)).mpr hh
  have ha : σ.padding b ∈ stageAxiomTheory := ⟨σ,b,by simpa [Sentence.quote_def] using hb,rfl⟩
  exact mdp (C_of_E_mp (Entailment.padding_iff σ b)) (by_axm ha)

end TruthLib.RigidityFullReflection
