import TruthLib.RigiditySlotAxiomNumbering
import TruthLib.RigidityPortableCompiler

/-! A direct cutoff from the *same* witnessed proof numbering. This interface does not assert an implementation of its witness matrices. -/
namespace TruthLib.RigidityFullReflection.RigidityCompactStages.slotLiteralFinal
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding


open slotLiteralAxioms

noncomputable abbrev theory : ArithmeticTheory := compactStageAxiomTheory compactPAInstanceCheck

noncomputable def proofMatrix : 𝚺ᴬ₀.Semisentence 3 :=
    nativeDirectProofMatrix (compactAxiomRow compactPAInstanceCheck)

private theorem proof_exact {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (d p : V) :
    (∃ w, V ⊧/![w,d,p] proofMatrix.val) ↔ Proof theory d p := by
  apply nativeDirectProofMatrix_exact
  intro q
  rw [compactAxiomRow_exact]
  change _ ↔ V ⊧/![q] (compactStageAxiomCh compactPAInstanceCheck).val
  exact ((compactStageAxiom_defined compactPAInstanceCheck (V := V)).iff (v := ![q])).symm

attribute [local irreducible] proofMatrix

theorem proof_iff_matrix {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (d p : M) :
    Proof theory d p ↔ ∃ w, M ⊧/![w,d,p] proofMatrix.val :=
  (proof_exact d p).symm

private def botCode : ℕ := 13

private theorem botCode_eq : botCode = (⌜(⊥ : ArithmeticSentence)⌝ : ℕ) := by
  have h := RigidityCompactLiteral.formulaTree_value (V := ℕ) (⊥ : ArithmeticSentence)
  change (⟪(3 : ℕ),0⟫ + 1) = _ at h
  exact (show botCode = ⟪(3 : ℕ),0⟫ + 1 by norm_num [botCode,pair]).trans h

noncomputable def stageCut : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  “k. ∃ d <⁺ k, ∃ w <⁺ k, !pairDef k d w ∧ !proofMatrix.val w d ↑botCode”

theorem stageCut_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k : M) :
    (M ⊧/![k] stageCut.val) ↔ ∃ d w : M,
      k = ⟪d,w⟫ ∧ M ⊧/![w,d,⌜(⊥ : ArithmeticSentence)⌝] proofMatrix.val := by
  simp [stageCut, botCode_eq, Semiformula.Evalb, Sentence.quote_eq_encode, numeral_eq_natCast]
  constructor
  · rintro ⟨d,_,w,_,hd,hw⟩
    exact ⟨d,w,hd,hw⟩
  · rintro ⟨d,w,rfl,hw⟩
    exact ⟨d,by simp,w,by simp,rfl,hw⟩

theorem stageCut_some_iff {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    (∃ k : M, M ⊧/![k] stageCut.val) ↔ Provable theory (⌜(⊥ : ArithmeticSentence)⌝ : M) := by
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨d,w,_,hw⟩ := (stageCut_eval k).mp hk
    exact ⟨d,(proof_iff_matrix _ _).mpr ⟨w,hw⟩⟩
  · rintro ⟨d,hd⟩
    obtain ⟨w,hw⟩ := (proof_iff_matrix _ _).mp hd
    exact ⟨_, (stageCut_eval _).mpr ⟨d,w,rfl,hw⟩⟩

noncomputable def stageCutCon : ArithmeticSentence := ∼(∃¹ stageCut.val)

theorem stageCutCon_equiv : 𝗜𝚺₁ ⊢ (stageCutCon 🡘 theory.consistent.val) := by
  apply complete 𝗜𝚺₁
  intro M _ _
  have h₁ : (M↓[ℒₒᵣ] ⊧ stageCutCon) ↔ ¬∃ k : M, M ⊧/![k] stageCut.val := by
    simp [stageCutCon, models_iff, Semiformula.Evalb]
  have h₂ : (M↓[ℒₒᵣ] ⊧ theory.consistent.val) ↔
      ¬Provable theory (⌜(⊥ : ArithmeticSentence)⌝ : M) := by
    exact (show (theory.consistent : ArithmeticSentence).Evalb (M := M) ![] ↔ _ from
      consistent.defined theory)
  have h := h₁.trans ((not_congr (stageCut_some_iff (M := M) )).trans h₂.symm)
  simpa [models_iff] using h

theorem stageCut_primrec : PrimrecPred (fun k : ℕ => ℕ ⊧/![k] stageCut.val) := by
  have h : Primrec (fun k : ℕ => k ::ᵥ (List.Vector.nil : List.Vector ℕ 0)) := by primrec
  exact ((delta0_primrec Empty.elim stageCut.sigma_prop).comp h).of_eq fun k => by
    simp [List.Vector.cons_get]

theorem theory_consistent : Entailment.Consistent theory := by
  apply Entailment.consistent_iff_unprovable_bot.mpr
  intro h
  have h' : omega ⊢ ⊥ := (compactOmega_equiv ⊥).mp (WeakerThan.pbl h)
  have : ℕ↓[ℒₒᵣ] ⊧ (⊥ : ArithmeticSentence) := models_of_provable models_omega h'
  simp at this

theorem stageCut_exists_least {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (h : Provable theory (⌜(⊥ : ArithmeticSentence)⌝ : V)) :
    ∃ k : V, (V ⊧/![k] stageCut.val) ∧ ∀ j < k, ¬(V ⊧/![j] stageCut.val) := by
  obtain ⟨k,hk⟩ := (stageCut_some_iff (M := V) ).mpr h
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
  have hp := (stageCut_some_iff (M := ℕ) ).mp ⟨k,hn⟩
  have hh : theory ⊢ (⊥ : ArithmeticSentence) := by simpa using hp
  exact (Entailment.consistent_iff_unprovable_bot.mp (theory_consistent )) hh

theorem omega_not_prove_stageCutCon : omega ⊬ stageCutCon := by
  let : Entailment.Consistent theory := (theory_consistent )
  let : 𝗣𝗔 ⪯ omega := WeakerThan.ofSubset PA_subset_omega
  let : 𝗣𝗔 ⪯ compactOmega := WeakerThan.ofSubset (fun q hq => (memCompactOmega q).mpr ⟨0,compactStage_containsPA 0 hq⟩)
  let : 𝗜𝚺₁ ⪯ theory := WeakerThan.trans
    (𝓣 := compactOmega) (WeakerThan.trans (𝓣 := 𝗣𝗔) inferInstance inferInstance) inferInstance
  intro h
  have h' : theory ⊢ stageCutCon := WeakerThan.pbl ((compactOmega_equiv _).mpr h)
  exact consistent_unprovable theory
    (mdp (C_of_E_mp (WeakerThan.pbl (stageCutCon_equiv ))) h')

#print axioms stageCut_some_iff
#print axioms stageCutCon_equiv
#print axioms omega_not_prove_stageCutCon
open TruthLib.RigidityPortableBounded ATPortableBounded

noncomputable def portableStageCut : Formula 1 :=
  (portableOf stageCut.val).getD (.neg (.eq .zero .zero))

theorem portableStageCut_exact (M : Type) [ORingStructure M] (x : M) :
    portableStageCut.holds ![x] ↔ M ⊧/![x] stageCut.val := by
  obtain ⟨f,ef,hf⟩ := portableOf_exact (Bounding.Hierarchy.zero_iff_bounded.mp stageCut.sigma_prop)
  simpa [portableStageCut,ef] using hf M ![x]

#print axioms stageCut_primrec
#print axioms portableStageCut_exact
end TruthLib.RigidityFullReflection.RigidityCompactStages.slotLiteralFinal
