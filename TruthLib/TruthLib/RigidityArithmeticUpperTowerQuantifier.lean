import TruthLib.RigidityArithmeticUpperTowerBoolean

/-! All internal quantifier instances in the limit. The forward existential direction takes a witness from the next stage. The converse re-presents an arbitrary limit witness together with the matrix and environment. -/
namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 600000

variable {C : Stages}
namespace Fragments
variable (F : Fragments C) {i : ℕ}

/-- Here the witness is allowed to be genuinely new in the next
model. Only the rank of the old matrix must be covered there. -/
theorem at_new_witness {p e : C.dom i}
    (hp : (ℒₒᵣ).IsSemisentence (len e+1) p) (x : C.dom (i+1)) :
    F.Sat (C.point i p) (C.point (i+1) x ∷ C.point i e) ↔
      F.S (i+1) (C.step i p) (x ∷ C.step i e) := by
  simpa only [C.point_adjoin,C.point_step] using F.at_ready (F.ready_witness hp x)

theorem ex_at_stage {p e : C.dom i} (hp : (ℒₒᵣ).IsSemisentence (len e+1) p) :
    F.Sat (^∃ (C.point i p)) (C.point i e) ↔
      ∃ x : C.dom (i+1), F.Sat (C.point i p) (C.point (i+1) x ∷ C.point i e) := by
  have hr := Language.IsSemisentence.exs_iff.mpr hp
  have hm := (F.ready_next hr).2.1
  rw [map_ex (C.step i) (C.elem i)] at hm
  rw [←C.point_ex,F.at_next hr,map_ex (C.step i) (C.elem i),F.exists_ (i+1) _ _ hm]
  exact exists_congr fun x => (F.at_new_witness hp x).symm

theorem all_at_stage {p e : C.dom i} (hp : (ℒₒᵣ).IsSemisentence (len e+1) p) :
    F.Sat (^∀ (C.point i p)) (C.point i e) ↔
      ∀ x : C.dom (i+1), F.Sat (C.point i p) (C.point (i+1) x ∷ C.point i e) := by
  have hr := Language.IsSemisentence.all_iff.mpr hp
  have hm := (F.ready_next hr).2.1
  rw [map_all (C.step i) (C.elem i)] at hm
  rw [←C.point_all,F.at_next hr,map_all (C.step i) (C.elem i),F.forall_ (i+1) _ _ hm]
  exact forall_congr' fun x => (F.at_new_witness hp x).symm

theorem sat_exists {p e : C.Limit} (hp : (ℒₒᵣ).IsSemisentence (len e+1) p) :
    F.Sat (^∃ p) e ↔ ∃ x : C.Limit, F.Sat p (x ∷ e) := by
  constructor
  · intro h
    obtain ⟨i,q,u,rfl,rfl⟩ := C.represented₂ p e
    obtain ⟨x,hx⟩ := (F.ex_at_stage ((C.point_binder q u).mp hp)).mp h
    exact ⟨_,hx⟩
  · rintro ⟨x,hx⟩
    obtain ⟨i,q,u,y,rfl,rfl,rfl⟩ := C.represented₃ p e x
    apply (F.ex_at_stage ((C.point_binder q u).mp hp)).mpr
    exact ⟨C.step i y,by rwa [C.point_step]⟩

theorem sat_forall {p e : C.Limit} (hp : (ℒₒᵣ).IsSemisentence (len e+1) p) :
    F.Sat (^∀ p) e ↔ ∀ x : C.Limit, F.Sat p (x ∷ e) := by
  constructor
  · intro h x
    obtain ⟨i,q,u,y,rfl,rfl,rfl⟩ := C.represented₃ p e x
    simpa only [C.point_step] using
      (F.all_at_stage ((C.point_binder q u).mp hp)).mp h (C.step i y)
  · intro h
    obtain ⟨i,q,u,rfl,rfl⟩ := C.represented₂ p e
    exact (F.all_at_stage ((C.point_binder q u).mp hp)).mpr fun x => h (C.point (i+1) x)

end Fragments

end TruthLib.RigidityArithmeticUpper.Tower
