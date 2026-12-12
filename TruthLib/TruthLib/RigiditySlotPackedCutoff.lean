import TruthLib.RigiditySlotConcreteCutoff
import TruthLib.RigidityDirectProofCutoffReadout

namespace TruthLib.RigidityFullReflection.RigidityCompactStages.slotLiteralFinal
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open slotLiteralAxioms
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem bottom13 : (⌜(⊥ : ArithmeticSentence)⌝ : V) = 13 := by
  have h := RigidityCompactLiteral.formulaTree_value (V := V) (⊥ : ArithmeticSentence)
  change (⟪(3 : V),0⟫ + 1) = _ at h
  exact h.symm.trans (by norm_num [pair])

/-- Literal chosen Aω checker at the same single witness index as the old
PR outer program. This is pointwise, not just equivalence of existence. -/
theorem stageCut_packed (d S B : V) :
    (V ⊧/![⟪d,⟪S,B⟫⟫] stageCut.val) ↔
      d ∈ S ∧ fstIdx d < B ∧ fstIdx d = {13} ∧
        ∀ i ∈ S, ∃ K < B, V ⊧/![K,i,S] (directProofRow (compactAxiomRow compactPAInstanceCheck)).val := by
  rw [stageCut_eval]
  constructor
  · rintro ⟨d',w',he,h⟩
    obtain ⟨rfl,rfl⟩ := pair_ext_iff.mp he
    rw [bottom13] at h
    exact (directProofMatrix_packed _ _ _ _ _).mp h
  · intro h
    refine ⟨d,⟪S,B⟫,rfl,?_⟩
    rw [bottom13]
    exact (directProofMatrix_packed _ _ _ _ _).mpr h

#print axioms stageCut_packed
end TruthLib.RigidityFullReflection.RigidityCompactStages.slotLiteralFinal
