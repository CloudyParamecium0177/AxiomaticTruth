import TruthLib.RigiditySlotPackedCutoff
import TruthLib.RigidityDirectRowMacroParts

namespace TruthLib.RigidityFullReflection.RigidityCompactStages.slotLiteralFinal
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open slotLiteralAxioms ATPortableBounded.DirectRow
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def selectedRowLeaves : Leaves :=
  SlotRow.rowLeaves (compactAxiomRow compactPAInstanceCheck)

/-- The checker used for consistency and the least hit, pointwise at its
original index and witnesses. All ten rule tags are retained in the typed
shared macro. The remaining cross-version export is of the leaf values. -/
theorem stageCut_rowShell_packed (d S B : V) :
    (V ⊧/![⟪d,⟪S,B⟫⟫] stageCut.val) ↔
      d ∈ S ∧ fstIdx d < B ∧ fstIdx d = {13} ∧
        ∀ i ∈ S, ∃ K < B, (shell selectedRowLeaves).holds ![K,i,S] := by
  simp only [stageCut_packed,selectedRowLeaves,SlotRow.shell_exact]

#print axioms stageCut_rowShell_packed
end TruthLib.RigidityFullReflection.RigidityCompactStages.slotLiteralFinal
