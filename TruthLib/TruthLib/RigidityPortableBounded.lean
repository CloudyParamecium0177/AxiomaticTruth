import TruthLib.RigidityReflectionStageCut
import TruthLib.Arithmetic.PortableCompiler

/-! A portable bounded de Bruijn syntax using only arithmetic primitives.
Its decoder is independent of the numeric native Gödel codes. -/
namespace TruthLib.RigidityPortableBounded
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open ATPortableBounded

def termOf : ClosedSemiterm ℒₒᵣ n → Term n :=
  TruthLib.Arithmetic.PortableCompiler.termOf

theorem termOf_correct {M : Type} [ORingStructure M] (t : ClosedSemiterm ℒₒᵣ n)
    (e : Fin n → M) : (termOf t).val e = t.valb e :=
  TruthLib.Arithmetic.PortableCompiler.termOf_correct t e

/-- Compilation in proposition form: one fixed standard tree works in
every model, including nonstandard valuations and internal bounds. -/
theorem portable_exists {n : ℕ} {φ : ArithmeticSemisentence n}
    (hφ : ℬ[<, ℒₒᵣ].Closure φ) :
    ∃ f : Formula n, ∀ (M : Type) [ORingStructure M] (e : Fin n → M), f.holds e ↔ M ⊧/e φ := by
  obtain ⟨f,_,hf⟩ := TruthLib.Arithmetic.PortableCompiler.portableOf_exact hφ
  exact ⟨f,hf⟩

theorem portable_stageCut :
    ∃ f : Formula 1, ∀ (M : Type) [ORingStructure M] (x : M),
      f.holds ![x] ↔ M ⊧/![x] RigidityFullReflection.stageCut.val := by
  obtain ⟨f,hf⟩ := portable_exists
    (Bounding.Hierarchy.zero_iff_bounded.mp RigidityFullReflection.stageCut.sigma_prop)
  exact ⟨f,fun M _ x => hf M ![x]⟩

end TruthLib.RigidityPortableBounded
