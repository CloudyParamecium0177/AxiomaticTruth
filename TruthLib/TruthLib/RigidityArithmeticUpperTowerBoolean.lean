import TruthLib.RigidityArithmeticUpperTowerPoints

/-! Transfer the bounded, Boolean and negation clauses to all internal codes of the limit by a common stage above their two signed ranks. -/
namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 600000

variable {C : Stages}
namespace Fragments
variable (F : Fragments C)

/-- Atomic correctness, in the stronger form covering all internally
coded bounded formulas, not only those of standard logical depth. -/
theorem sat_bounded {p e : C.Limit} (hp : (ℒₒᵣ).IsSemisentence (len e) p)
    (hb : IsBounded p) : F.Sat p e ↔ BoundedSatisfied e p := by
  obtain ⟨i,q,u,rfl,rfl⟩ := C.represented₂ p e
  have hq := (C.point_legal q u).mp hp
  have hq' := (C.point_isBounded q).mp hb
  rw [F.at_next hq,C.point_boundedSat]
  exact (F.bounded (i+1) _ _ ((map_isBounded (C.step i) (C.elem i) q).mpr hq')
    (F.ready_next hq).2.1).trans (map_boundedSat (C.step i) (C.elem i) u q)

theorem sat_boolean (d : Bool) {p q e : C.Limit}
    (hp : (ℒₒᵣ).IsSemisentence (len e) p) (hq : (ℒₒᵣ).IsSemisentence (len e) q) :
    F.Sat (boolCode d p q) e ↔ TruthOp d (F.Sat p e) (F.Sat q e) := by
  obtain ⟨i,r,s,u,rfl,rfl,rfl⟩ := C.represented₃ p q e
  have hr := (C.point_legal r u).mp hp
  have hs := (C.point_legal s u).mp hq
  have ht : (ℒₒᵣ).IsSemisentence (len u) (boolCode d r s) := by
    cases d
    · exact Language.IsSemisentence.or_iff.mpr ⟨hr,hs⟩
    · exact Language.IsSemisentence.and_iff.mpr ⟨hr,hs⟩
  have hm := (F.ready_next ht).2.1
  rw [map_bool (C.step i) (C.elem i)] at hm
  rw [←C.point_bool,F.at_next ht,F.at_next hr,F.at_next hs,map_bool (C.step i) (C.elem i)]
  exact F.boolean (i+1) _ _ _ _ hm

theorem sat_neg {p e : C.Limit} (hp : (ℒₒᵣ).IsSemisentence (len e) p) :
    F.Sat (neg ℒₒᵣ p) e ↔ ¬F.Sat p e := by
  obtain ⟨i,q,u,rfl,rfl⟩ := C.represented₂ p e
  have hq := (C.point_legal q u).mp hp
  rw [←C.point_neg,F.at_next (Language.IsSemisentence.neg_iff.mpr hq),F.at_next hq,
    map_neg (C.step i) (C.elem i)]
  exact F.negate (i+1) _ _ (F.ready_next hq)

end Fragments

end TruthLib.RigidityArithmeticUpper.Tower
