import TruthLib.RigidityReflectionStageAxioms

/-! The same native stage-bearing proof relation feeds the consistency
sentence and the fixed bounded numerical cutoff. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

noncomputable def stageProofMatrix : ℬ[<, ℒₒᵣ].Semisentence 3 :=
  (ISigma1.exists_matrix_provable (proof stageAxiomTheory).sigma.sigma_prop).choose

theorem stage_proof_iff_matrix {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (d p : M) :
    Proof stageAxiomTheory d p ↔ ∃ w, M ⊧/![w,d,p] stageProofMatrix.val := by
  have h := (ISigma1.exists_matrix_provable (proof stageAxiomTheory).sigma.sigma_prop).choose_spec
  have hs := models_iff_of_provable_iff h M (![d,p] : Fin 2 → M)
  rw [Semiformula.eval_ex] at hs
  exact ((Proof.defined (V := M) (T := stageAxiomTheory)).df (v := ![d,p])).symm.trans hs

private noncomputable abbrev botCode : ℕ := ⌜(⊥ : ArithmeticSentence)⌝

noncomputable def stageCut : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  “k. ∃ d <⁺ k, ∃ w <⁺ k, !pairDef k d w ∧ !stageProofMatrix.val w d ↑botCode”

theorem stageCut_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k : M) :
    (M ⊧/![k] stageCut.val) ↔ ∃ d w : M,
      k = ⟪d,w⟫ ∧ M ⊧/![w,d,⌜(⊥ : ArithmeticSentence)⌝] stageProofMatrix.val := by
  simp [stageCut, Semiformula.Evalb, Sentence.quote_eq_encode, numeral_eq_natCast]
  constructor
  · rintro ⟨d,_,w,_,hd,hw⟩
    exact ⟨d,w,hd,hw⟩
  · rintro ⟨d,w,rfl,hw⟩
    exact ⟨d,by simp,w,by simp,rfl,hw⟩

theorem stageCut_some_iff {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    (∃ k : M, M ⊧/![k] stageCut.val) ↔ Provable stageAxiomTheory (⌜(⊥ : ArithmeticSentence)⌝ : M) := by
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨d,w,_,hw⟩ := (stageCut_eval k).mp hk
    exact ⟨d,(stage_proof_iff_matrix _ _).mpr ⟨w,hw⟩⟩
  · rintro ⟨d,hd⟩
    obtain ⟨w,hw⟩ := (stage_proof_iff_matrix _ _).mp hd
    exact ⟨_, (stageCut_eval _).mpr ⟨d,w,rfl,hw⟩⟩

noncomputable def stageCutCon : ArithmeticSentence := ∼(∃¹ stageCut.val)

theorem stageCutCon_equiv : 𝗜𝚺₁ ⊢ (stageCutCon 🡘 stageAxiomTheory.consistent.val) := by
  apply complete 𝗜𝚺₁
  intro M _ _
  have h₁ : (M↓[ℒₒᵣ] ⊧ stageCutCon) ↔ ¬∃ k : M, M ⊧/![k] stageCut.val := by
    simp [stageCutCon, models_iff, Semiformula.Evalb]
  have h₂ : (M↓[ℒₒᵣ] ⊧ stageAxiomTheory.consistent.val) ↔
      ¬Provable stageAxiomTheory (⌜(⊥ : ArithmeticSentence)⌝ : M) := by
    exact (show (stageAxiomTheory.consistent : ArithmeticSentence).Evalb (M := M) ![] ↔ _ from
      consistent.defined stageAxiomTheory)
  have h := h₁.trans ((not_congr (stageCut_some_iff (M := M))).trans h₂.symm)
  simpa [models_iff] using h

theorem stageCut_primrec : PrimrecPred (fun k : ℕ => ℕ ⊧/![k] stageCut.val) := by
  have h : Primrec (fun k : ℕ => k ::ᵥ (List.Vector.nil : List.Vector ℕ 0)) := by primrec
  exact ((delta0_primrec Empty.elim stageCut.sigma_prop).comp h).of_eq fun k => by
    simp [List.Vector.cons_get]

theorem stageAxiomTheory_consistent : Entailment.Consistent stageAxiomTheory := by
  apply Entailment.consistent_iff_unprovable_bot.mpr
  intro h
  have h' : omega ⊢ ⊥ := WeakerThan.pbl h
  have : ℕ↓[ℒₒᵣ] ⊧ (⊥ : ArithmeticSentence) := models_of_provable models_omega h'
  simp at this

theorem stageCut_exists_least {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (h : Provable stageAxiomTheory (⌜(⊥ : ArithmeticSentence)⌝ : V)) :
    ∃ k : V, (V ⊧/![k] stageCut.val) ∧ ∀ j < k, ¬(V ⊧/![j] stageCut.val) := by
  obtain ⟨k,hk⟩ := (stageCut_some_iff (M := V)).mpr h
  have hd : 𝚺ᴬ₀-Predicate[V] (fun k : V => V ⊧/![k] stageCut.val) via stageCut := .mk <| by
    intro v
    have he : (![v 0] : Fin 1 → V) = v := by
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      rw [hj]
      rfl
    change (V ⊧/v stageCut.val) ↔ V ⊧/![v 0] stageCut.val
    rw [he]
  exact ISigma0.least_number hd.to_definable hk

theorem stageCut_no_standard_hit {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k : ℕ) :
    ¬(M ⊧/![(k : M)] stageCut.val) := by
  intro h
  have hn := (sigmaZero_absolute (V := M) stageCut ![k]).mpr (by
    simpa [Matrix.constant_eq_singleton, Function.comp_def] using h)
  have hp := (stageCut_some_iff (M := ℕ)).mp ⟨k,hn⟩
  have hh : stageAxiomTheory ⊢ (⊥ : ArithmeticSentence) := by simpa using hp
  exact (Entailment.consistent_iff_unprovable_bot.mp stageAxiomTheory_consistent) hh

theorem omega_not_prove_stageCutCon : omega ⊬ stageCutCon := by
  let : Entailment.Consistent stageAxiomTheory := stageAxiomTheory_consistent
  let : 𝗣𝗔 ⪯ omega := WeakerThan.ofSubset PA_subset_omega
  let : 𝗜𝚺₁ ⪯ stageAxiomTheory := WeakerThan.trans
    (𝓣 := omega) (WeakerThan.trans (𝓣 := 𝗣𝗔) inferInstance inferInstance) inferInstance
  intro h
  have h' : stageAxiomTheory ⊢ stageCutCon := WeakerThan.pbl h
  exact consistent_unprovable stageAxiomTheory
    (mdp (C_of_E_mp (WeakerThan.pbl stageCutCon_equiv)) h')

end TruthLib.RigidityFullReflection
