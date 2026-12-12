import TruthLib.RigidityArithmeticUpperTowerTraceDual
import TruthLib.RigidityArithmeticUpperTowerTraceSubst

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 750000

namespace Trace
open ATPortableBounded
open ATPortableBounded.GroundTrace (bv bin atom prop ValueRow TermRow FormulaRow Computes)
set_option maxHeartbeats 1350000
set_option maxRecDepth 2600
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Every ground query here is expressed using the common raw arithmetic
constructors. In particular the native formula language, truth clauses,
numbering and value function are no longer inputs to the conclusion. -/
theorem reading {S : M → Prop} (h : GroundTruth (groundLanguage M) S) :
    GroundTrace.Reading S where
  eqn := by
    intro t u a b ht hu
    obtain ⟨ht',rfl⟩ := value ht
    obtain ⟨hu',rfl⟩ := value hu
    rw [eq_code]
    exact h.eqn _ _ ht' hu'
  neg := by
    intro p q hp
    obtain ⟨hp',rfl⟩ := dual hp
    exact h.neg _ hp'
  conj := by
    intro p q a b hp hq
    rw [and_code]
    exact h.conj _ _ (dual hp).1 (dual hq).1
  all := by
    intro p q hp f g hf
    rw [all_code]
    refine (h.all p (dual hp).1 f (fun a => value (hf a).1)).trans ?_
    apply forall_congr'
    intro a
    rw [subst_one (value (hf a).1).1.isSemiterm (hf a).2]
    rfl
  induction := h.induction

theorem marked {S : M → Prop} {b : M} (h : MarkedGround (groundLanguage M) S b) :
    GroundTrace.Marked S b := ⟨reading h.1,h.2⟩

/-- An actual countable PA model satisfying the raw arithmetic trace
clauses, for the same numerical index selected by the slot checker. -/
theorem countable_reading :
    ∃ (A : Type) (_ : ORingStructure A) (_ : A↓[ℒₒᵣ] ⊧* 𝗣𝗔) (_ : Countable A)
        (S : A → Prop) (b : A), GroundTrace.Marked S b := by
  obtain ⟨A,hA,hP,hC,S,b,hm⟩ := countable_marked_ground
  exact ⟨A,hA,hP,hC,S,b,marked hm⟩
end Trace

end TruthLib.RigidityArithmeticUpper.Tower
