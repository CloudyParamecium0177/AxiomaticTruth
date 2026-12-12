import TruthLib.PAAxiomPrefixes
import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.PartialTruth
import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions

/-! Exact native arithmetic assignment closure for bounded internal
formulas. All arities and numeral lengths live inside the model. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic PAAxiomPrefixes
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def closeByAssignment (p e : M) : M :=
  subst ℒₒᵣ (numeralVector e) p

theorem closeByAssignment_wf {p e : M} (hp : IsSemiformula ℒₒᵣ (len e) p) :
    IsSemiformula ℒₒᵣ 0 (closeByAssignment p e) :=
  hp.subst (numeralVector_semiterVec e)

theorem closeByAssignment_closed {p e : M} (hp : (ℒₒᵣ).IsSemisentence (len e) p) :
    (ℒₒᵣ).IsSentence (closeByAssignment p e) :=
  hp.subst (numeralVector_semiterVec e) (numeralVector_shift e)

theorem closeByAssignment_bounded {p e : M} (hp : IsSemiformula ℒₒᵣ (len e) p)
    (hb : IsBounded p) : IsBounded (closeByAssignment p e) :=
  IsBounded.subst (numeralVector_semiterVec e) hp hb

theorem numeralVector_all_values (e b : M) : termValVec b (len e) (numeralVector e) = e := by
  have h := (numeralVector_semiterVec e).isUTerm
  apply nth_ext' (len e) (by simp [h]) rfl
  intro i hi
  rw [nth_termValVec h hi,numeralVector_nth hi,termVal_numeral]

theorem closeByAssignment_bounded_eval {p e : M} (hp : IsSemiformula ℒₒᵣ (len e) p)
    (hb : IsBounded p) (b : M) :
    BoundedSatisfied b (closeByAssignment p e) ↔ BoundedSatisfied e p := by
  unfold closeByAssignment
  rw [BoundedSatisfied.subst (numeralVector_semiterVec e) hp hb,numeralVector_all_values]

theorem closeByAssignment_one (p a : M) :
    closeByAssignment p (adjoin a (0 : M)) = substs1 ℒₒᵣ (numeral a) p := by
  have h : numeralVector (adjoin a (0 : M)) = adjoin (numeral a) (0 : M) := by
    apply nth_ext' (1 : M) (by simp) (by simp)
    intro i hi
    have H : i = 0 := lt_one_iff_eq_zero.mp hi
    subst i
    rw [numeralVector_nth (by simp)]
    simp
  simp [closeByAssignment,substs1,h]

#print axioms closeByAssignment_closed
#print axioms closeByAssignment_bounded_eval
#print axioms closeByAssignment_one
end TruthLib.RigidityArithmeticUpper.SatBlock
