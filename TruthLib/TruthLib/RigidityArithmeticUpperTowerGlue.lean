import TruthLib.RigidityArithmeticUpperTowerTransport

/-! Glue literal partial satisfaction by agreement only at two-sided admitted ranks. All code pairs have an exact next-stage readout; witnesses may lie beyond an older initial segment. -/
namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 600000

variable {C : Stages}

/-- Only partial truth is required at each stage. The scope is the
actual pullback through the normalizer. Passing to every other stage
allows a newly chosen cutoff to exceed all the elements of the source.
The coherence premise is imposed only where both signs lie in scope. -/
structure Fragments (C : Stages) where
  cutoff : ∀ i, C.dom i
  S : ∀ i, C.dom i → C.dom i → Prop
  above : ∀ i x, C.step i x ≤ cutoff (i+1)
  agrees : ∀ i p e, Ready (cutoff i) (len e) p →
    (S (i+1) (C.step i p) (C.step i e) ↔ S i p e)
  boolean : ∀ i d p q e, SigmaPullback (cutoff i) (len e) (boolCode d p q) →
    (S i (boolCode d p q) e ↔ TruthOp d (S i p e) (S i q e))
  negate : ∀ i p e, Ready (cutoff i) (len e) p → (S i (neg ℒₒᵣ p) e ↔ ¬S i p e)
  exists_ : ∀ i p e, SigmaPullback (cutoff i) (len e) (^∃ p) →
    (S i (^∃ p) e ↔ ∃ x, S i p (x ∷ e))
  forall_ : ∀ i p e, SigmaPullback (cutoff i) (len e) (^∀ p) →
    (S i (^∀ p) e ↔ ∀ x, S i p (x ∷ e))
  bounded : ∀ i p e, IsBounded p → SigmaPullback (cutoff i) (len e) p →
    (S i p e ↔ BoundedSatisfied e p)
  coded : ∀ i, LocallyCoded (fun p : C.dom i => (ℒₒᵣ).IsSentence p ∧ S i p 0)

namespace Fragments
variable (F : Fragments C) {i j : ℕ}

def Sat (p e : C.Limit) : Prop :=
  ∃ i, ∃ q u : C.dom i, C.point i q = p ∧ C.point i u = e ∧
    Ready (F.cutoff i) (len u) q ∧ F.S i q u

def TrueSentence (p : C.Limit) : Prop := F.Sat p 0

theorem ready_next {p e : C.dom i} (hp : (ℒₒᵣ).IsSemisentence (len e) p) :
    Ready (F.cutoff (i+1)) (len (C.step i e)) (C.step i p) := by
  rw [←map_len (C.step i) (C.elem i)]
  exact map_ready_above (C.step i) (C.elem i) (F.above i) hp

theorem ready_witness {p e : C.dom i} (hp : (ℒₒᵣ).IsSemisentence (len e+1) p)
    (x : C.dom (i+1)) :
    Ready (F.cutoff (i+1)) (len (x ∷ C.step i e)) (C.step i p) := by
  have h := map_ready_above (C.step i) (C.elem i) (F.above i) hp
  simpa [map_len (C.step i) (C.elem i)] using h

theorem persistent (h : i ≤ j) {p e : C.dom i}
    (hp : Ready (F.cutoff i) (len e) p) :
    Ready (F.cutoff j) (len (C.transit h e)) (C.transit h p) ∧
    (F.S j (C.transit h p) (C.transit h e) ↔ F.S i p e) := by
  induction j, h using Nat.le_induction with
  | base => simpa only [C.transit_self] using And.intro hp (Iff.rfl : F.S i p e ↔ F.S i p e)
  | succ j h ih =>
    rw [C.transit_succ h,C.transit_succ h]
    exact ⟨F.ready_next ih.1.1,(F.agrees j _ _ ih.1).trans ih.2⟩

/-- Different presentations of the same pair in the direct limit
must be compared at a common later stage, not by choosing a least one. -/
theorem at_ready {p e : C.dom i} (hp : Ready (F.cutoff i) (len e) p) :
    F.Sat (C.point i p) (C.point i e) ↔ F.S i p e := by
  refine ⟨?_,fun h => ⟨i,p,e,rfl,rfl,hp,h⟩⟩
  rintro ⟨j,q,u,hq,hu,hq',h⟩
  have hi := le_max_left i j
  have hj := le_max_right i j
  have he : C.transit hj q = C.transit hi p := by
    apply C.point_injective (max i j)
    rwa [C.point_transit,C.point_transit]
  have he' : C.transit hj u = C.transit hi e := by
    apply C.point_injective (max i j)
    rwa [C.point_transit,C.point_transit]
  have hh := (F.persistent hj hq').2.mpr h
  rw [he,he'] at hh
  exact (F.persistent hi hp).2.mp hh

theorem at_next {p e : C.dom i} (hp : (ℒₒᵣ).IsSemisentence (len e) p) :
    F.Sat (C.point i p) (C.point i e) ↔ F.S (i+1) (C.step i p) (C.step i e) := by
  simpa only [C.point_step] using F.at_ready (F.ready_next hp)

theorem typed {p e : C.Limit} (h : F.Sat p e) : (ℒₒᵣ).IsSemisentence (len e) p := by
  obtain ⟨i,q,u,rfl,rfl,hq,_⟩ := h
  change (ℒₒᵣ).IsSemisentence (len (C.stageEnd i u)) (C.stageEnd i q)
  rw [←map_len (C.stageEnd i) (C.stageEnd_elementary i)]
  exact (map_semisentence (C.stageEnd i) (C.stageEnd_elementary i) _ _).mpr hq.1

end Fragments

end TruthLib.RigidityArithmeticUpper.Tower
