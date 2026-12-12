import PropSnd.Hilbert.Generator

namespace PropSnd.PublicExamples
open LO LO.FirstOrder LO.FirstOrder.Arithmetic

open PropSnd.Arithmetic Code PropSnd.Hilbert PropSnd.Hilbert.Generator
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- For a fixed row, the same concrete certificate works for every premise list. -/
theorem selection_uniform_in_context (s a : V) (hs : SentSeq s) (ha : a < len s) :
    ∃ d : V, ∀ Γ : V, HProof Γ d (Θ s a) :=
  ⟨certificate.eval ⟪s,a⟫, fun _ => certificate_ok s a hs ha⟩

#print axioms PropSnd.Hilbert.Generator.pa_acceptance

#print axioms selection_uniform_in_context
end PropSnd.PublicExamples
