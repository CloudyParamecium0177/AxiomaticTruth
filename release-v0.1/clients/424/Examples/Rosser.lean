import PropSnd.Hilbert.Rosser

namespace PropSnd.PublicExamples
open LO LO.FirstOrder LO.FirstOrder.Arithmetic

open PropSnd.Arithmetic Code PropSnd.Hilbert
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem pure_cuts (Γ a b : V) (ab : HPr Γ (imp a b)) (ha : HPr Γ a) :
    Rosser.Provable Γ b :=
  Rosser.mp ((Rosser.iff_hpr Γ _).mpr ab) ((Rosser.iff_hpr Γ _).mpr ha)

#print axioms pure_cuts
end PropSnd.PublicExamples
