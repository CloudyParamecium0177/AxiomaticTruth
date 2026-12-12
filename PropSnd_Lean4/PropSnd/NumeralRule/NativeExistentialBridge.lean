import PropSnd.NumeralRule.NativeExistentialObject
import PropSnd.NumeralRule.NativeExpandedBase

/-! Typed and untyped models, including every raw bounded-induction
instance, pass in both directions by the same operation on predicates. -/
namespace PropSnd.NumeralRule.NativeExistential
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Witness Code PositiveHistory

def universalTheory (typed : Bool) : Theory L :=
  if typed then rigidityTheory else NativeExpanded.untypedTheory

theorem universal_presentation (typed : Bool) : NativeExpanded.Presentation (universalTheory typed) := by
  cases typed
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {T : V → Prop}

theorem models_universal (typed : Bool) :
    (expanded T).toStruc ⊧* universalTheory typed ↔
      Clauses T ∧ Simul.Reg T ∧ IDelta0 T ∧ (typed = true → Typing T) := by
  cases typed
  · change (expanded T).toStruc ⊧* NativeExpanded.untypedTheory ↔ _
    rw [NativeExpanded.untyped_reg_model,NativeExpanded.untyped_model]
    exact ⟨fun ⟨⟨cl,hi⟩,rg⟩ => ⟨cl,rg,hi,by simp⟩,fun ⟨cl,rg,hi,_⟩ => ⟨⟨cl,hi⟩,rg⟩⟩
  · change (expanded T).toStruc ⊧* rigidityTheory ↔ _
    rw [models_rigidityTheory]
    letI := expanded T
    change (V ⊧ₘ* CTminus + inductionRaw ∧ Simul.Reg T) ↔ _
    rw [ModelsTheory.add_iff]
    change (((expanded T).toStruc ⊧* CTminus ∧ (expanded T).toStruc ⊧* inductionRaw) ∧ Simul.Reg T) ↔ _
    rw [models_CTminus_old,models_inductionRaw_iff]
    exact ⟨fun ⟨⟨⟨cl,ht⟩,hi⟩,rg⟩ => ⟨cl,rg,hi,fun _ => ht⟩,
      fun ⟨cl,rg,hi,ht⟩ => ⟨⟨⟨cl,ht rfl⟩,hi⟩,rg⟩⟩

theorem to_universal (typed : Bool) (h : (expanded T).toStruc ⊧* theory typed) :
    (expanded (pull T)).toStruc ⊧* universalTheory typed := by
  obtain ⟨cl,rg,hi,ht⟩ := (models_theory typed).mp h
  exact (models_universal typed).mpr
    ⟨existential_to_universal cl,pull_reg rg,pull_induction hi,fun hb => pull_typing (ht hb)⟩

theorem to_existential (typed : Bool) (h : (expanded T).toStruc ⊧* universalTheory typed) :
    (expanded (pull T)).toStruc ⊧* theory typed := by
  obtain ⟨cl,rg,hi,ht⟩ := (models_universal typed).mp h
  exact (models_theory typed).mpr
    ⟨universal_to_existential cl,pull_reg rg,pull_induction hi,fun hb => pull_typing (ht hb)⟩

theorem models_iff_pull (typed : Bool) :
    (expanded T).toStruc ⊧* theory typed ↔
    (expanded (pull T)).toStruc ⊧* universalTheory typed :=
  ⟨to_universal typed,fun h => by simpa only [pull_twice] using to_existential typed h⟩

/-- Full object-language interpretation in the original existential source. -/
theorem interpret_universal (typed : Bool) (σ : Sentence L)
    (h : universalTheory typed ⊢ σ) :
    theory typed ⊢ substT (preimageTruth dualP) σ := by
  refine proveInPA (fun _ hm => Or.inl (Or.inl (Or.inl hm))) _ ?_
  intro W _ _ U hu
  apply (models_substT _ _ _).mpr
  rw [predOf_preimageTruth]
  exact sound! h (to_universal typed hu)

theorem interpret_existential (typed : Bool) (σ : Sentence L) (h : theory typed ⊢ σ) :
    universalTheory typed ⊢ substT (preimageTruth dualP) σ := by
  refine proveIn (universal_presentation typed).sub _ ?_
  intro W _ _ U _ hu
  apply (models_substT _ _ _).mpr
  rw [predOf_preimageTruth]
  exact sound! h (to_existential typed hu)

end PropSnd.NumeralRule.NativeExistential
