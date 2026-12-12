import TruthLib.RigidityPortableBounded
import TruthLib.RigidityNativeConcreteCutoff

namespace TruthLib.RigidityPortableBounded
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ATPortableBounded

def lowerTerm : Term (n+1) → Option (Term n) :=
  TruthLib.Arithmetic.PortableCompiler.lowerTerm

theorem lowerTerm_shift (t : ClosedSemiterm ℒₒᵣ n) :
    lowerTerm (termOf (Rew.bShift t)) = some (termOf t) :=
  TruthLib.Arithmetic.PortableCompiler.lowerTerm_shift t

def portableOf : ArithmeticSemisentence n → Option (Formula n) :=
  TruthLib.Arithmetic.PortableCompiler.portableOf

theorem portableOf_exact {n : Nat} {φ : ArithmeticSemisentence n}
    (hφ : ℬ[<, ℒₒᵣ].Closure φ) :
    ∃ f : Formula n, portableOf φ = some f ∧
       ∀ (M : Type) [ORingStructure M] (e : Fin n → M), f.holds e ↔ M ⊧/e φ :=
  TruthLib.Arithmetic.PortableCompiler.portableOf_exact hφ

noncomputable def concretePortableStageCut : Formula 1 :=
  (portableOf RigidityFullReflection.concreteStageCut.val).getD (.neg (.eq .zero .zero))

theorem concretePortableStageCut_exact (M : Type) [ORingStructure M] (x : M) :
    concretePortableStageCut.holds ![x] ↔ M ⊧/![x] RigidityFullReflection.concreteStageCut.val := by
  obtain ⟨f,ef,hf⟩ := portableOf_exact
    (Bounding.Hierarchy.zero_iff_bounded.mp RigidityFullReflection.concreteStageCut.sigma_prop)
  simpa [concretePortableStageCut,ef] using hf M ![x]

#print axioms portableOf_exact
#print axioms concretePortableStageCut_exact
end TruthLib.RigidityPortableBounded
