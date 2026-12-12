import TruthLib.RigidityReflectionCoherentNumbering

/-! A direct cutoff from the *same* witnessed proof numbering. This interface does not assert an implementation of its witness matrices. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding


structure NativeCutoffNumbering where
  axiomCheck : NativePAInstanceCheck
  proofMatrix : 𝚺ᴬ₀.Semisentence 3
  proof_exact {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (d p : V) :
    (∃ w, V ⊧/![w,d,p] proofMatrix.val) ↔ Proof axiomCheck.specifiedStageAxiomTheory d p

namespace NativeCutoffNumbering
variable (F : NativeCutoffNumbering)

noncomputable abbrev theory : ArithmeticTheory := F.axiomCheck.specifiedStageAxiomTheory

theorem proof_iff_matrix {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (d p : M) :
    Proof F.theory d p ↔ ∃ w, M ⊧/![w,d,p] F.proofMatrix.val :=
  (F.proof_exact d p).symm

private noncomputable abbrev botCode : ℕ := ⌜(⊥ : ArithmeticSentence)⌝

noncomputable def stageCut : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  “k. ∃ d <⁺ k, ∃ w <⁺ k, !pairDef k d w ∧ !F.proofMatrix.val w d ↑botCode”

theorem stageCut_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k : M) :
    (M ⊧/![k] (stageCut F).val) ↔ ∃ d w : M,
      k = ⟪d,w⟫ ∧ M ⊧/![w,d,⌜(⊥ : ArithmeticSentence)⌝] F.proofMatrix.val := by
  simp [stageCut, Semiformula.Evalb, Sentence.quote_eq_encode, numeral_eq_natCast]
  constructor
  · rintro ⟨d,_,w,_,hd,hw⟩
    exact ⟨d,w,hd,hw⟩
  · rintro ⟨d,w,rfl,hw⟩
    exact ⟨d,by simp,w,by simp,rfl,hw⟩

theorem stageCut_some_iff {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    (∃ k : M, M ⊧/![k] (stageCut F).val) ↔ Provable F.theory (⌜(⊥ : ArithmeticSentence)⌝ : M) := by
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨d,w,_,hw⟩ := ((stageCut_eval F) k).mp hk
    exact ⟨d,(F.proof_iff_matrix _ _).mpr ⟨w,hw⟩⟩
  · rintro ⟨d,hd⟩
    obtain ⟨w,hw⟩ := (F.proof_iff_matrix _ _).mp hd
    exact ⟨_, ((stageCut_eval F) _).mpr ⟨d,w,rfl,hw⟩⟩

noncomputable def stageCutCon : ArithmeticSentence := ∼(∃¹ (stageCut F).val)

theorem stageCutCon_equiv : 𝗜𝚺₁ ⊢ ((stageCutCon F) 🡘 F.theory.consistent.val) := by
  apply complete 𝗜𝚺₁
  intro M _ _
  have h₁ : (M↓[ℒₒᵣ] ⊧ (stageCutCon F)) ↔ ¬∃ k : M, M ⊧/![k] (stageCut F).val := by
    simp [stageCutCon, models_iff, Semiformula.Evalb]
  have h₂ : (M↓[ℒₒᵣ] ⊧ F.theory.consistent.val) ↔
      ¬Provable F.theory (⌜(⊥ : ArithmeticSentence)⌝ : M) := by
    exact (show (F.theory.consistent : ArithmeticSentence).Evalb (M := M) ![] ↔ _ from
      consistent.defined F.theory)
  have h := h₁.trans ((not_congr (stageCut_some_iff (M := M) F)).trans h₂.symm)
  simpa [models_iff] using h

theorem stageCut_primrec : PrimrecPred (fun k : ℕ => ℕ ⊧/![k] (stageCut F).val) := by
  have h : Primrec (fun k : ℕ => k ::ᵥ (List.Vector.nil : List.Vector ℕ 0)) := by primrec
  exact ((delta0_primrec Empty.elim (stageCut F).sigma_prop).comp h).of_eq fun k => by
    simp [List.Vector.cons_get]

theorem theory_consistent : Entailment.Consistent F.theory := by
  apply Entailment.consistent_iff_unprovable_bot.mpr
  intro h
  have h' : omega ⊢ ⊥ := WeakerThan.pbl h
  have : ℕ↓[ℒₒᵣ] ⊧ (⊥ : ArithmeticSentence) := models_of_provable models_omega h'
  simp at this

theorem stageCut_exists_least {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (h : Provable F.theory (⌜(⊥ : ArithmeticSentence)⌝ : V)) :
    ∃ k : V, (V ⊧/![k] (stageCut F).val) ∧ ∀ j < k, ¬(V ⊧/![j] (stageCut F).val) := by
  obtain ⟨k,hk⟩ := (stageCut_some_iff (M := V) F).mpr h
  have hd : 𝚺ᴬ₀-Predicate[V] (fun k : V => V ⊧/![k] (stageCut F).val) via (stageCut F) := .mk <| by
    intro v
    have he : (![v 0] : Fin 1 → V) = v := by
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      rw [hj]
      rfl
    change (V ⊧/v (stageCut F).val) ↔ V ⊧/![v 0] (stageCut F).val
    rw [he]
  exact ISigma0.least_number hd.to_definable hk

theorem stageCut_no_standard_hit {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k : ℕ) :
    ¬(M ⊧/![(k : M)] (stageCut F).val) := by
  intro h
  have hn := (sigmaZero_absolute (V := M) (stageCut F) ![k]).mpr (by
    simpa [Matrix.constant_eq_singleton, Function.comp_def] using h)
  have hp := (stageCut_some_iff (M := ℕ) F).mp ⟨k,hn⟩
  have hh : F.theory ⊢ (⊥ : ArithmeticSentence) := by simpa using hp
  exact (Entailment.consistent_iff_unprovable_bot.mp (theory_consistent F)) hh

theorem omega_not_prove_stageCutCon : omega ⊬ (stageCutCon F) := by
  let : Entailment.Consistent F.theory := (theory_consistent F)
  let : 𝗣𝗔 ⪯ omega := WeakerThan.ofSubset PA_subset_omega
  let : 𝗜𝚺₁ ⪯ F.theory := WeakerThan.trans
    (𝓣 := omega) (WeakerThan.trans (𝓣 := 𝗣𝗔) inferInstance inferInstance) inferInstance
  intro h
  have h' : F.theory ⊢ (stageCutCon F) := WeakerThan.pbl h
  exact consistent_unprovable F.theory
    (mdp (C_of_E_mp (WeakerThan.pbl (stageCutCon_equiv F))) h')

#print axioms stageCut_some_iff
#print axioms stageCutCon_equiv
#print axioms omega_not_prove_stageCutCon
end NativeCutoffNumbering
end TruthLib.RigidityFullReflection
