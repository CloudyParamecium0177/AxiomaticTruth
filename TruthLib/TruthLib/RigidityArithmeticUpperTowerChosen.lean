import TruthLib.SlotChosenMarkerCheck
import TruthLib.PortableMarkedGround
import TruthLib.RigidityArithmeticUpperTowerSource

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 750000

open ATPortableBounded
open ATPortableBounded.SlotDictionary.Frozen.Data
open TruthLib.RigidityFullReflection.Frozen (chosenHit_exact chosenMarker_stageCut)
open TruthLib.RigidityFullReflection.SlotDictionary (dictionaryHit)
open TruthLib.RigidityFullReflection.RigidityCompactStages.slotLiteralFinal
attribute [local irreducible] stageCut chosen chosenMarker dictionaryHit

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Agreement at every index, not merely equivalence of existence. -/
theorem chosen_at (b : M) :
    chosenMarker.holds (fun _ => b) ↔ M ⊧/![b] stageCut.val := by
  simpa only [Matrix.constant_eq_singleton] using chosenMarker_stageCut b

theorem marked_iff {T : M → Prop} {b : M} :
    MarkedGround (groundLanguage M) T b ↔
      GroundTruth (groundLanguage M) T ∧ FirstHit b := by
  constructor
  · rintro ⟨h,_,hb,hf⟩
    exact ⟨h,(chosen_at b).mp hb,fun i hi h' => hf i hi ((chosen_at i).mpr h')⟩
  · rintro ⟨h,hb⟩
    exact ⟨h,hb.large,(chosen_at b).mpr hb.1,
      fun i hi h' => hb.2 i hi ((chosen_at i).mp h')⟩

/-- Exact input to the portable single-witness readout, with all
arithmetic and stronger truth facts available on the same carrier. -/
theorem countable_chosen_source :
    ∃ (M : Type) (_ : ORingStructure M) (_ : M↓[ℒₒᵣ] ⊧* 𝗣𝗔) (_ : Countable M)
        (T : M → Prop) (b : M),
      MarkedGround (groundLanguage M) T b ∧
      dictionaryHit chosen b ∧ (∀ i < b, ¬dictionaryHit chosen i) ∧
      FirstHit b ∧ NativeCT0 T ∧ LocallyCoded T ∧
      (∀ p : M, (ℒₒᵣ).IsSentence p → Provable 𝗣𝗔 p → T p) ∧
      ∃! z : M, Table T b z ∧ ∀ i : M, i ∈ z ↔ i < b ∧ (ℒₒᵣ).IsSentence i ∧ T i := by
  obtain ⟨A,_,_,_,b,hb,_⟩ := countable_marked
  exact ⟨A.carrier,A.arith,A.pa,A.small,A.T,b,marked_iff.mpr ⟨A.ground,hb⟩,
    (chosenHit_exact b).mpr hb.1,fun i hi h => hb.2 i hi ((chosenHit_exact i).mp h),
    hb,A.ct,A.coded,fun _ => A.reflects,A.canonical_table b⟩

theorem countable_marked_ground :
    ∃ (M : Type) (_ : ORingStructure M) (_ : M↓[ℒₒᵣ] ⊧* 𝗣𝗔) (_ : Countable M)
        (T : M → Prop) (b : M), MarkedGround (groundLanguage M) T b := by
  obtain ⟨M,hA,hP,hC,T,b,hm,_⟩ := countable_chosen_source
  exact ⟨M,hA,hP,hC,T,b,hm⟩

end TruthLib.RigidityArithmeticUpper.Tower
