import AlphaCentauri.Bootstrapping.Interpretability.Soundness
import TruthLib.RigidityArithmeticUpperCutTableMixedAtoms

/-! Mixed proof codes are checked in the *source*. First discharge all
actually available finite assumptions (including the native theory below
the proof code), then translate the resulting logical derivation by the
verified internal soundness theorem. No truth induction on the outer model
or assumption of a standard length proof is involved. -/
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem cutProof_finite_rebase (T : Theory L) [T.Δ₁] {d f : M}
    (hd : RelativeDerivation T (fun p => p ∈ f) d) :
    ∃ g : M, (∀ p ∈ g, p ∈ T.Δ₁Class ∨ p ∈ f) ∧
      RelativeDerivation (∅ : Theory L) (fun p => p ∈ g) d := by
  obtain ⟨b,hb,hcheck⟩ := hd
  obtain ⟨u,hub,hu⟩ := finset_comprehension₁ (Γ := 𝚺)
    (P := fun p : M => p ∈ T.Δ₁Class) (by definability) d
  refine ⟨u ∪ f,?_,b,hb,?_⟩
  · intro p hp
    rcases mem_cup_iff.mp hp with h|h
    · exact Or.inl ((hu p (exp_monotone.mp ((exp_le_of_mem h).trans_lt hub))).mp h)
    · exact Or.inr h
  intro e he
  obtain ⟨hle,h⟩ := hcheck e he
  refine ⟨hle,?_⟩
  rcases h with ⟨hs,h⟩ | ⟨s,p,rfl,hs,hp,hf⟩
  · rcases h with h|h|h|h|h|h|h|h|h|⟨s,p,rfl,hp,hT⟩
    · exact Or.inl ⟨hs,by disj 1; exact h⟩
    · exact Or.inl ⟨hs,by disj 2; exact h⟩
    · exact Or.inl ⟨hs,by disj 3; exact h⟩
    · exact Or.inl ⟨hs,by disj 4; exact h⟩
    · exact Or.inl ⟨hs,by disj 5; exact h⟩
    · exact Or.inl ⟨hs,by disj 6; exact h⟩
    · exact Or.inl ⟨hs,by disj 7; exact h⟩
    · exact Or.inl ⟨hs,by disj 8; exact h⟩
    · exact Or.inl ⟨hs,by disj 9; exact h⟩
    · have hp' : p < axm s p := by simp
      exact Or.inr ⟨s,p,rfl,by simpa using hs,hp,
        mem_cup_iff.mpr (Or.inl ((hu p (hp'.trans_le hle)).mpr hT))⟩
  · exact Or.inr ⟨s,p,rfl,hs,hp,mem_cup_iff.mpr (Or.inr hf)⟩

theorem cutProof_discharge {g d : M} (hg : ∀ p ∈ g, L.IsSentence p)
    (hd : RelativeDerivation (∅ : Theory L) (fun p => p ∈ g) d) :
    Derivable (∅ : Theory L) (fstIdx d ∪ negatives (L := L) g) := by
  let a := negatives (L := L) g
  have hsent (q : M) (hq : q ∈ a) : L.IsSentence q := by
    obtain ⟨p,hp,rfl⟩ := mem_negatives.mp hq
    exact Language.IsSemisentence.neg_iff.mpr (hg p hp)
  have ha : IsFormulaSet L a := fun q hq => (hsent q hq).1
  have he : setShift L a = a := by
    apply mem_ext
    intro q
    rw [mem_setShift_iff]
    constructor
    · rintro ⟨p,hp,rfl⟩
      simpa [(hsent p hp).shift_eq] using hp
    · intro hq
      exact ⟨q,hq,(hsent q hq).shift_eq.symm⟩
  apply relative_deduction_aux (∅ : Theory L) ha he _ hd
  intro p hp
  apply Derivable.em (p := p)
  · simp [ha,(hg p hp).1]
  · simp
  · exact mem_cup_iff.mpr (Or.inr (mem_negatives.mpr ⟨p,hp,rfl⟩))

theorem cutProof_translate (a : M) {s : M}
    (hs : Derivable (∅ : Theory L) s) :
    Derivable (𝗣𝗔 : ArithmeticTheory) (translateSet ℒₒᵣ L (cutInterpretationTable a) s) := by
  have h : TranslatedDerivable (𝗣𝗔 : ArithmeticTheory) L (cutInterpretationTable a) s :=
    TranslatedDerivable.of_derivable (fun _ h => TruthLib.PAAxiomValidity.pa_axiom_sentence h)
      (cutInterpretationTable_sound 𝗣𝗔 a) symbolsStandard
      (fun p hp _ => absurd hp (not_mem_empty_Δ₁Class p)) hs
  have hq := IsFormulaSet.translateSet (cutInterpretationTable_typed a) hs.isFormulaSet
  refine Derivable.cut (^⊤ : M) (Derivable.verum (by simp [hq]) (by simp)) ?_
  apply Derivable.wk (by simp [hq]) _ h
  intro p hp
  rcases mem_cup_iff.mp hp with h₁ | h₂
  · exact mem_bitInsert_iff.mpr (Or.inr h₁)
  obtain ⟨i,_,rfl⟩ := mem_negDomSet_iff.mp h₂
  apply mem_bitInsert_iff.mpr
  left
  rw [cutInterpretationTable_domain]
  change neg ℒₒᵣ (substs1 ℒₒᵣ (^&i) (^⊤ : M)) = _
  simp [substs1]

end TruthLib.RigidityArithmeticUpper.CutLanguage
