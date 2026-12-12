import TruthLib.ModelTheory.EndChains

namespace TruthLib.PublicExamples
open FFL FFL.FirstOrder Tarski.Structure ModelTheory.EndChains
universe u

theorem fails_at_some_stage {L : Language} {ℬ : Bounding L}
    (C : ElementaryChain.{u} L) (n : ℕ) (h : ¬ℬ.IsInitial (C.step n).emb) :
    ∃ m : ℕ, ¬ℬ.IsInitial (C.of m) := by
  by_contra! hs
  exact h ((initial_iff C).mpr hs n)

#print axioms fails_at_some_stage
end TruthLib.PublicExamples
