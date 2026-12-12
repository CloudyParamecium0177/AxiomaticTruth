import TruthLib.RigidityArithmeticUpperTowerGlue

/-! Every finite tuple of the union has a common stage. Reindexing formula codes and environments at that stage is arithmetic elementary transport. -/
namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 600000

namespace Stages
variable (C : Stages) {i : ℕ}

theorem represented₂ (x y : C.Limit) :
    ∃ i, ∃ a b : C.dom i, x = C.point i a ∧ y = C.point i b := by
  obtain ⟨i,_,a,rfl⟩ := C.represented 0 x
  obtain ⟨j,h,b,rfl⟩ := C.represented i y
  exact ⟨j,C.transit h a,b,(C.point_transit h a).symm,rfl⟩

theorem represented₃ (x y z : C.Limit) :
    ∃ i, ∃ a b c : C.dom i, x = C.point i a ∧ y = C.point i b ∧ z = C.point i c := by
  obtain ⟨i,a,b,rfl,rfl⟩ := C.represented₂ x y
  obtain ⟨j,h,c,rfl⟩ := C.represented i z
  exact ⟨j,C.transit h a,C.transit h b,c,(C.point_transit h a).symm,(C.point_transit h b).symm,rfl⟩

theorem point_zero (i : ℕ) : C.point i 0 = 0 := by
  change C.stageEnd i 0 = 0
  simp

theorem point_succ (p : C.dom i) : C.point i (p+1) = C.point i p + 1 := by
  change C.stageEnd i (p+1) = C.stageEnd i p + 1
  simp

theorem point_semisentence (n p : C.dom i) :
    (ℒₒᵣ).IsSemisentence (C.point i n) (C.point i p) ↔ (ℒₒᵣ).IsSemisentence n p :=
  map_semisentence (C.stageEnd i) (C.stageEnd_elementary i) n p

theorem point_len (e : C.dom i) : C.point i (len e) = len (C.point i e) :=
  map_len (C.stageEnd i) (C.stageEnd_elementary i) e

theorem point_legal (p e : C.dom i) :
    (ℒₒᵣ).IsSemisentence (len (C.point i e)) (C.point i p) ↔ (ℒₒᵣ).IsSemisentence (len e) p := by
  rw [←C.point_len,C.point_semisentence]

theorem point_binder (p e : C.dom i) :
    (ℒₒᵣ).IsSemisentence (len (C.point i e)+1) (C.point i p) ↔
      (ℒₒᵣ).IsSemisentence (len e+1) p := by
  rw [←C.point_len,←C.point_succ,C.point_semisentence]

theorem point_adjoin (x e : C.dom i) : C.point i (x ∷ e) = (C.point i x ∷ C.point i e) :=
  map_adjoin (C.stageEnd i) (C.stageEnd_elementary i) x e

theorem point_neg (p : C.dom i) : C.point i (neg ℒₒᵣ p) = neg ℒₒᵣ (C.point i p) :=
  map_neg (C.stageEnd i) (C.stageEnd_elementary i) p

theorem point_bool (d : Bool) (p q : C.dom i) :
    C.point i (boolCode d p q) = boolCode d (C.point i p) (C.point i q) :=
  map_bool (C.stageEnd i) (C.stageEnd_elementary i) d p q

theorem point_ex (p : C.dom i) : C.point i (^∃ p) = (^∃ (C.point i p) : C.Limit) :=
  map_ex (C.stageEnd i) (C.stageEnd_elementary i) p

theorem point_all (p : C.dom i) : C.point i (^∀ p) = (^∀ (C.point i p) : C.Limit) :=
  map_all (C.stageEnd i) (C.stageEnd_elementary i) p

theorem point_isBounded (p : C.dom i) : IsBounded (C.point i p) ↔ IsBounded p :=
  map_isBounded (C.stageEnd i) (C.stageEnd_elementary i) p

theorem point_boundedSat (e p : C.dom i) :
    BoundedSatisfied (C.point i e) (C.point i p) ↔ BoundedSatisfied e p :=
  map_boundedSat (C.stageEnd i) (C.stageEnd_elementary i) e p

end Stages

end TruthLib.RigidityArithmeticUpper.Tower
