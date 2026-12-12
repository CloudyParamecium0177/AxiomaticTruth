import TruthLib.RigidityArithmeticUpperTowerQuantifier
import TruthLib.RigidityArithmeticUpperTrace

/-! A bounded limit interval has no new elements beyond its old stage. Its truth table can therefore be taken at the next stage and transported as one element of the union. -/
namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 600000

variable {C : Stages}
namespace Fragments
variable (F : Fragments C)

theorem truth_typed {p : C.Limit} (hp : F.TrueSentence p) : (ℒₒᵣ).IsSentence p := by
  have h := F.typed (e:=0) hp
  simpa using h

theorem truth_at_next {i : ℕ} (p : C.dom i) :
    F.TrueSentence (C.point i p) ↔
      (ℒₒᵣ).IsSentence (C.step i p) ∧ F.S (i+1) (C.step i p) 0 := by
  have h₁ : (ℒₒᵣ).IsSentence (C.point i p) ↔ (ℒₒᵣ).IsSentence p := by
    simpa only [C.point_zero] using C.point_semisentence 0 p
  have h₂ : (ℒₒᵣ).IsSentence (C.step i p) ↔ (ℒₒᵣ).IsSentence p := by
    simpa using map_semisentence (C.step i) (C.elem i) 0 p
  have h₃ (hp : (ℒₒᵣ).IsSentence p) :
      F.TrueSentence (C.point i p) ↔ F.S (i+1) (C.step i p) 0 := by
    simpa [TrueSentence,C.point_zero] using
      F.at_next (p:=p) (e:=0) (by simpa using hp)
  constructor
  · intro h
    have hp := h₁.mp (F.truth_typed h)
    exact ⟨h₂.mpr hp,(h₃ hp).mp h⟩
  · rintro ⟨hp,hq⟩
    exact (h₃ (h₂.mp hp)).mpr hq

/-- Every internally bounded initial segment of *the limit* has one
truth-table code. No assertion that truth is arithmetic is involved. -/
theorem locally_coded : LocallyCoded F.TrueSentence := by
  intro b
  obtain ⟨i,_,a,rfl⟩ := C.represented 0 b
  obtain ⟨s,hs⟩ := F.coded (i+1) (C.step i a)
  refine ⟨C.point (i+1) s,?_⟩
  intro p hp
  obtain ⟨q,rfl⟩ := C.point_initial a p hp
  have hq := (C.point_lt q a).mp hp
  have h := hs (C.step i q) ((C.step i).emb_lt_emb.mpr hq)
  have hm : C.point (i+1) (C.step i q) ∈ C.point (i+1) s ↔ C.step i q ∈ s :=
    (C.stageEnd (i+1)).emb_mem_emb_iff
  rw [C.point_step] at hm
  exact hm.trans (h.trans (F.truth_at_next q).symm)

theorem trace_induction : PAInductionTruth.TraceInduction F.TrueSentence :=
  traceInduction_of_locallyCoded F.locally_coded

end Fragments

end TruthLib.RigidityArithmeticUpper.Tower
