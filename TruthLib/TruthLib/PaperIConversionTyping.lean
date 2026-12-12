import TruthLib.DefinableElements
import TruthLib.ModernClosedTyping

/-! Paper I, §5: the actual least-template interpretation rejects
nonsentences and has an available vacuous template for every legal
sentence, including arbitrary model-internal codes. -/
namespace TruthLib.DefinableElements
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem legal_sentence_iff_has_presentation (s : M) :
    (ℒₒᵣ).IsSemisentence 0 s ↔ ∃ f x : M, Presentation s f x := by
  rw [closedPresentation_iff]
  constructor
  · rintro ⟨f, t, hf, ht, hs⟩
    exact ⟨f, termVal 0 t, hf, t, ht, hs, rfl⟩
  · rintro ⟨f, _, hf, t, ht, hs, _⟩
    exact ⟨f, t, hf, ht, hs⟩

theorem toUnaryParams_typed {ξ : Type} (D : M → M → Prop) (S : Semiformula DefLanguage ξ 2)
    (p : ξ → M) (s : M) (h : (toUnaryParams S).Eval (s := expanded D) ![s] p) :
    (ℒₒᵣ).IsSemisentence 0 s := by
  obtain ⟨f, x, _, hp, _⟩ := (eval_toUnaryParams D S p s).mp h
  exact (legal_sentence_iff_has_presentation s).mpr ⟨f, x, hp⟩

theorem toUnary_typed (D : M → M → Prop) (S : Semisentence DefLanguage 2) (s : M)
    (h : (toUnary S).Eval (s := expanded D) ![s] Empty.elim) :
    (ℒₒᵣ).IsSemisentence 0 s := by
  apply toUnaryParams_typed D S Empty.elim s
  rwa [toUnaryParams_empty]

end TruthLib.DefinableElements
