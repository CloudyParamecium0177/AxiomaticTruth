import TruthLib.RigidityReflectionSpecifiedStageAxioms

/-! The same *new specified-stage* native proof relation feeds the consistency sentence and the fixed bounded cutoff. The stored Δ₀ matrix is selected, not an exported executable term; there is no pointwise comparison with the previous numbering. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

noncomputable def specifiedStageProofMatrix : ℬ[<, ℒₒᵣ].Semisentence 3 :=
  (ISigma1.exists_matrix_provable (proof specifiedStageAxiomTheory).sigma.sigma_prop).choose

theorem specified_stage_proof_iff_matrix {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (d p : M) :
    Proof specifiedStageAxiomTheory d p ↔ ∃ w, M ⊧/![w,d,p] specifiedStageProofMatrix.val := by
  have h := (ISigma1.exists_matrix_provable (proof specifiedStageAxiomTheory).sigma.sigma_prop).choose_spec
  have hs := models_iff_of_provable_iff h M (![d,p] : Fin 2 → M)
  rw [Semiformula.eval_ex] at hs
  exact ((Proof.defined (V := M) (T := specifiedStageAxiomTheory)).df (v := ![d,p])).symm.trans hs

private noncomputable abbrev botCode : ℕ := ⌜(⊥ : ArithmeticSentence)⌝

noncomputable def specifiedStageCut : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  “k. ∃ d <⁺ k, ∃ w <⁺ k, !pairDef k d w ∧ !specifiedStageProofMatrix.val w d ↑botCode”

theorem specifiedStageCut_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k : M) :
    (M ⊧/![k] specifiedStageCut.val) ↔ ∃ d w : M,
      k = ⟪d,w⟫ ∧ M ⊧/![w,d,⌜(⊥ : ArithmeticSentence)⌝] specifiedStageProofMatrix.val := by
  simp [specifiedStageCut, Semiformula.Evalb, Sentence.quote_eq_encode, numeral_eq_natCast]
  constructor
  · rintro ⟨d,_,w,_,hd,hw⟩
    exact ⟨d,w,hd,hw⟩
  · rintro ⟨d,w,rfl,hw⟩
    exact ⟨d,by simp,w,by simp,rfl,hw⟩

theorem specifiedStageCut_some_iff {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    (∃ k : M, M ⊧/![k] specifiedStageCut.val) ↔ Provable specifiedStageAxiomTheory (⌜(⊥ : ArithmeticSentence)⌝ : M) := by
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨d,w,_,hw⟩ := (specifiedStageCut_eval k).mp hk
    exact ⟨d,(specified_stage_proof_iff_matrix _ _).mpr ⟨w,hw⟩⟩
  · rintro ⟨d,hd⟩
    obtain ⟨w,hw⟩ := (specified_stage_proof_iff_matrix _ _).mp hd
    exact ⟨_, (specifiedStageCut_eval _).mpr ⟨d,w,rfl,hw⟩⟩

noncomputable def specifiedStageCutCon : ArithmeticSentence := ∼(∃¹ specifiedStageCut.val)

theorem specifiedStageCutCon_equiv : 𝗜𝚺₁ ⊢ (specifiedStageCutCon 🡘 specifiedStageAxiomTheory.consistent.val) := by
  apply complete 𝗜𝚺₁
  intro M _ _
  have h₁ : (M↓[ℒₒᵣ] ⊧ specifiedStageCutCon) ↔ ¬∃ k : M, M ⊧/![k] specifiedStageCut.val := by
    simp [specifiedStageCutCon, models_iff, Semiformula.Evalb]
  have h₂ : (M↓[ℒₒᵣ] ⊧ specifiedStageAxiomTheory.consistent.val) ↔
      ¬Provable specifiedStageAxiomTheory (⌜(⊥ : ArithmeticSentence)⌝ : M) := by
    exact (show (specifiedStageAxiomTheory.consistent : ArithmeticSentence).Evalb (M := M) ![] ↔ _ from
      consistent.defined specifiedStageAxiomTheory)
  have h := h₁.trans ((not_congr (specifiedStageCut_some_iff (M := M))).trans h₂.symm)
  simpa [models_iff] using h

theorem specifiedStageCut_primrec : PrimrecPred (fun k : ℕ => ℕ ⊧/![k] specifiedStageCut.val) := by
  have h : Primrec (fun k : ℕ => k ::ᵥ (List.Vector.nil : List.Vector ℕ 0)) := by primrec
  exact ((delta0_primrec Empty.elim specifiedStageCut.sigma_prop).comp h).of_eq fun k => by
    simp [List.Vector.cons_get]

theorem specifiedStageAxiomTheory_consistent : Entailment.Consistent specifiedStageAxiomTheory := by
  apply Entailment.consistent_iff_unprovable_bot.mpr
  intro h
  have h' : omega ⊢ ⊥ := WeakerThan.pbl h
  have : ℕ↓[ℒₒᵣ] ⊧ (⊥ : ArithmeticSentence) := models_of_provable models_omega h'
  simp at this

theorem specifiedStageCut_exists_least {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (h : Provable specifiedStageAxiomTheory (⌜(⊥ : ArithmeticSentence)⌝ : V)) :
    ∃ k : V, (V ⊧/![k] specifiedStageCut.val) ∧ ∀ j < k, ¬(V ⊧/![j] specifiedStageCut.val) := by
  obtain ⟨k,hk⟩ := (specifiedStageCut_some_iff (M := V)).mpr h
  have hd : 𝚺ᴬ₀-Predicate[V] (fun k : V => V ⊧/![k] specifiedStageCut.val) via specifiedStageCut := .mk <| by
    intro v
    have he : (![v 0] : Fin 1 → V) = v := by
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      rw [hj]
      rfl
    change (V ⊧/v specifiedStageCut.val) ↔ V ⊧/![v 0] specifiedStageCut.val
    rw [he]
  exact ISigma0.least_number hd.to_definable hk

theorem specifiedStageCut_no_standard_hit {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k : ℕ) :
    ¬(M ⊧/![(k : M)] specifiedStageCut.val) := by
  intro h
  have hn := (sigmaZero_absolute (V := M) specifiedStageCut ![k]).mpr (by
    simpa [Matrix.constant_eq_singleton, Function.comp_def] using h)
  have hp := (specifiedStageCut_some_iff (M := ℕ)).mp ⟨k,hn⟩
  have hh : specifiedStageAxiomTheory ⊢ (⊥ : ArithmeticSentence) := by simpa using hp
  exact (Entailment.consistent_iff_unprovable_bot.mp specifiedStageAxiomTheory_consistent) hh

theorem omega_not_prove_specifiedStageCutCon : omega ⊬ specifiedStageCutCon := by
  let : Entailment.Consistent specifiedStageAxiomTheory := specifiedStageAxiomTheory_consistent
  let : 𝗣𝗔 ⪯ omega := WeakerThan.ofSubset PA_subset_omega
  let : 𝗜𝚺₁ ⪯ specifiedStageAxiomTheory := WeakerThan.trans
    (𝓣 := omega) (WeakerThan.trans (𝓣 := 𝗣𝗔) inferInstance inferInstance) inferInstance
  intro h
  have h' : specifiedStageAxiomTheory ⊢ specifiedStageCutCon := WeakerThan.pbl h
  exact consistent_unprovable specifiedStageAxiomTheory
    (mdp (C_of_E_mp (WeakerThan.pbl specifiedStageCutCon_equiv)) h')

end TruthLib.RigidityFullReflection
