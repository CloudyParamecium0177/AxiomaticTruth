import TruthLib.RigidityArithmeticUpperTowerGround
import TruthLib.RigidityArithmeticUpperTowerExistence
import TruthLib.RigidityArithmeticUpperTowerTables

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 750000

open TruthLib.RigidityFullReflection (omega)
open TruthLib.RigidityFullReflection.RigidityCompactStages.slotLiteralFinal
open ATPortableBounded
attribute [local irreducible] proofMatrix stageCut

/-- The carrier, truth predicate, exact least witnessed proof index and
canonical source table are supplied together. The portable readout is
only the common ground-language interface; the stronger native facts
are retained explicitly. -/
theorem countable_ground_source :
    ∃ (M : Type) (_ : ORingStructure M) (_ : M↓[ℒₒᵣ] ⊧* 𝗣𝗔) (_ : Countable M)
        (T : M → Prop) (b z : M),
      GroundTruth (groundLanguage M) T ∧ NativeCT0 T ∧ LocallyCoded T ∧
      (∀ p : M, (ℒₒᵣ).IsSentence p → Provable 𝗣𝗔 p → T p) ∧
      M↓[ℒₒᵣ] ⊧* omega ∧ M↓[ℒₒᵣ] ⊧ (∼stageCutCon : ArithmeticSentence) ∧
      FirstHit b ∧ (∀ n : ℕ, (n : M) < b) ∧
      portableStageCut.holds ![b] ∧ (∀ y < b, ¬portableStageCut.holds ![y]) ∧
      (∃ d w : M, b = ⟪d,w⟫ ∧
        (M ⊧/![w,d,⌜(⊥ : ArithmeticSentence)⌝] proofMatrix.val) ∧
        Proof TruthLib.RigidityFullReflection.RigidityCompactStages.slotLiteralFinal.theory
          d (⌜(⊥ : ArithmeticSentence)⌝ : M)) ∧
      z < Exp.exp b ∧ (∀ i : M, i ∈ z ↔ i < b ∧ (ℒₒᵣ).IsSentence i ∧ T i) ∧
      ∀ u : M, u < Exp.exp b → (∀ i < b, i ∈ u ↔ T i) → u = z := by
  obtain ⟨A,hΩ,hφ,_,b,hb,hlarge⟩ := countable_marked
  obtain ⟨z,⟨hz,hbits⟩,_⟩ := A.canonical_table b
  obtain ⟨d,_,hu⟩ := table_unique A.coded b
  exact ⟨A.carrier,A.arith,A.pa,A.small,A.T,b,z,A.ground,A.ct,A.coded,fun _ => A.reflects,
    hΩ,hφ,hb,hlarge,hb.portable.1,hb.portable.2,hb.checker,hz.1,hbits,
    fun u hul huh => (hu u ⟨hul,huh⟩).trans (hu z hz).symm⟩

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Same arithmetic carrier, not a transfer between differently coded
models. If another predicate has the stipulated initial signs, both the
least evidence and every bit of the canonical source table are fixed. -/
theorem same_carrier_marker_table {T U : M → Prop} {b z : M}
    (hb : FirstHit b) (hz : Table T b z) (hag : ∀ i < b, T i ↔ U i) :
    FirstHit b ∧ Table U b z ∧
      ∀ c u : M, FirstHit c → Table U c u → c = b ∧ u = z := by
  have hu := hz.agrees_iff.mpr hag
  refine ⟨hb,hu,?_⟩
  intro c u hc hv
  have h := hc.unique hb
  subst c
  refine ⟨rfl,mem_ext ?_⟩
  intro i
  exact (hv.exact i).trans (hu.exact i).symm

end TruthLib.RigidityArithmeticUpper.Tower
