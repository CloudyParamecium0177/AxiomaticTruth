import TruthLib.RigidityArithmeticUpperTowerBound

/-! The arithmetic induction lemma applied to the predicate obtained at the limit. -/
namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open ATPortableBounded
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem bit_induction (s : M) : PredBoundedInduction (fun x : M => x ∈ s) :=
  TruthLib.Arithmetic.LocalCoding.bit_induction s

/-- Full bounded induction, not only induction on a sequence of
direct queries. The source predicate may be non-arithmetical. -/
theorem bounded_induction_of_codes {T : M → Prop} (h : LocallyCoded T) :
    PredBoundedInduction T :=
  TruthLib.Arithmetic.LocalCoding.bounded_induction_of_codes h

theorem Fragments.bounded_induction {C : Stages} (F : Fragments C) :
    PredBoundedInduction F.TrueSentence := bounded_induction_of_codes F.locally_coded

end TruthLib.RigidityArithmeticUpper.Tower
