import Foundation.FirstOrder.Arithmetic.HFS.PRF
import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Iteration

namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace RigidityCompactStages

set_option maxHeartbeats 180000
set_option linter.unnecessarySimpa false
def seedBlueprint (step : 𝚺ᴬ₁.Semisentence 2) : PR.Blueprint 1 where
  zero := .mkSigma “z s. z = s”
  succ := .mkSigma “z x j s. !step z x”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def seedConstruction (step : 𝚺ᴬ₁.Semisentence 2) (f : V → V)
    (hf : ∀ z x : V, (V ⊧/![z,x] step.val) ↔ z = f x) :
    PR.Construction V (seedBlueprint step) where
  zero := fun s => s 0
  succ := fun _ _ x => f x
  zero_defined := .mk fun v => by
    change _ ↔ v 0 = v 1
    simp [seedBlueprint,Semiformula.Evalb]
  succ_defined := .mk fun v => by
    have h := hf (v 0) (v 1)
    change (Semiformula.Eval v Empty.elim (step.val /[ #0, #1 ])) ↔
      v 0 = f (v 1)
    rw [Semiformula.eval_substs]
    simpa only [Semiformula.Evalb,Matrix.comp_vecCons',Matrix.constant_eq_singleton,
      Function.comp_def,Matrix.empty_eq,Semiterm.val_bvar] using h


theorem seed_result_zero (step : 𝚺ᴬ₁.Semisentence 2) (f : V → V)
    (hf : ∀ z x : V, (V ⊧/![z,x] step.val) ↔ z = f x) (a : V) :
    (seedConstruction step f hf).result ![a] 0 = a := by
  rw [PR.Construction.result_zero]
  rfl

theorem seed_result_succ (step : 𝚺ᴬ₁.Semisentence 2) (f : V → V)
    (hf : ∀ z x : V, (V ⊧/![z,x] step.val) ↔ z = f x) (a n : V) :
    (seedConstruction step f hf).result ![a] (n+1) = f ((seedConstruction step f hf).result ![a] n) := by
  rw [PR.Construction.result_succ]
  rfl

#print axioms seed_result_succ
end
end RigidityCompactStages
end TruthLib.RigidityFullReflection
