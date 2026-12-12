import TruthLib.PortableGroundTruth
import TruthLib.RigidityArithmeticUpperTowerModel

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic ATPortableBounded
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def groundLanguage (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    GroundLanguage M where
  closedTerm := (ℒₒᵣ).IsClosedSemiterm 0
  sentence := (ℒₒᵣ).IsSentence
  unary := (ℒₒᵣ).IsSemisentence 1
  eqn := qqEQ
  neg := neg ℒₒᵣ
  conj := qqAnd
  all := qqAll
  value := termVal 0
  instantiate := substs1 ℒₒᵣ

theorem NativeCT0.ground {T : M → Prop} (h : NativeCT0 T) :
    GroundTruth (groundLanguage M) T where
  eqn := fun _ _ ht hu => h.clauses.eq ht hu
  neg := fun _ hp => h.negate hp
  conj := fun _ _ hp hq => h.clauses.and hp hq
  all := by
    intro p hp f hf
    refine (h.clauses.all hp).trans (forall_congr' fun a => ?_)
    have hn : (ℒₒᵣ).IsClosedSemiterm 0 (numeral a) :=
      Language.IsClosedSemiterm.numeral 0 a
    exact h.regular₁ hp hn (hf a).1 (by rw [termVal_numeral]; exact (hf a).2.symm)
  induction := h.induction

theorem CountableCT.ground (A : CountableCT) :
    GroundTruth (groundLanguage A.carrier) A.T := A.ct.ground

#print axioms NativeCT0.ground
#print axioms CountableCT.ground
end TruthLib.RigidityArithmeticUpper.Tower
