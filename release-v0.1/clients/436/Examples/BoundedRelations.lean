import TruthLib.BoundedRelations

namespace TruthLib.PublicExamples
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open DefinableElements.BoundedRelations
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem unbounded_symbol {R : ℕ → Type} (A : Tarski.Structure (relational R) M)
    {n : ℕ} (a : Fin n → M) (θ : Semiformula ((ℒₒᵣ).add (relational R)) (Fin n) 2)
    (q : ArithmeticSemisentence 1 → M)
    (h : ∀ (φ : ArithmeticSemisentence 1) (b : M),
      θ.Eval (s := expand A) ![q φ,b] a ↔ M ⊧/![b] φ) :
    ∃ k, ∃ r : R k, ∀ c : M, ∃ v, A.rel r v ∧ ∃ i, ¬ v i < c := by
  have hn : ¬ Bounded A := fun hb => noUSB A hb a θ q h
  unfold DefinableElements.BoundedRelations.Bounded at hn
  push Not at hn
  simpa only [not_lt] using hn

#print axioms unbounded_symbol
end TruthLib.PublicExamples
