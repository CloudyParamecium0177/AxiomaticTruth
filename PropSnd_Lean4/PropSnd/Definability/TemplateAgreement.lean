import PropSnd.Definability.USBToUTB
import Mathlib.Tactic.NormNum

namespace PropSnd.Definability
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open LO.FirstOrder.Arithmetic.Bootstrapping
variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

/-- Evaluation of standard outer logical structure with arbitrary internal
term data. Quantifier nodes pass an extended environment to their body.
Atom interpretation is independent of the history of a code's construction. -/
inductive CodeSemantics (A : List M → M → M → M → Prop) : List M → M → Prop → Prop
  | rel e k r v : CodeSemantics A e (qqRel k r v) (A e k r v)
  | nrel e k r v : CodeSemantics A e (qqNRel k r v) (¬ A e k r v)
  | verum e : CodeSemantics A e qqVerum True
  | falsum e : CodeSemantics A e qqFalsum False
  | and e p q P Q : CodeSemantics A e p P → CodeSemantics A e q Q →
      CodeSemantics A e (qqAnd p q) (P ∧ Q)
  | or e p q P Q : CodeSemantics A e p P → CodeSemantics A e q Q →
      CodeSemantics A e (qqOr p q) (P ∨ Q)
  | all e p (P : M → Prop) : (∀ a, CodeSemantics A (a :: e) p (P a)) →
      CodeSemantics A e (qqAll p) (∀ a, P a)
  | ex e p (P : M → Prop) : (∀ a, CodeSemantics A (a :: e) p (P a)) →
      CodeSemantics A e (qqEx p) (∃ a, P a)

private theorem CodeSemantics.agreeAux (A : List M → M → M → M → Prop)
    {e s P} (h : CodeSemantics A e s P) :
    ∀ {t Q}, CodeSemantics A e t Q → s = t → (P ↔ Q) := by
  induction h <;> intro t R g eqn <;> cases g <;>
    simp only [qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqEx,
      add_right_cancel_iff, pair_ext_iff] at eqn <;>
    rcases eqn with ⟨tag, h⟩ <;>
    (try norm_num at tag) <;> (try rcases h with ⟨h₁,h₂,h₃⟩) <;> subst_vars <;>
    first | rfl | (apply and_congr <;> apply_rules) | (apply or_congr <;> apply_rules) |
      (apply forall_congr'; intro a; apply_rules) | (apply exists_congr; intro a; apply_rules)

theorem CodeSemantics.agree (A : List M → M → M → M → Prop)
    {e s P Q} (h : CodeSemantics A e s P) (g : CodeSemantics A e s Q) : P ↔ Q :=
  CodeSemantics.agreeAux A h g rfl

end PropSnd.Definability
