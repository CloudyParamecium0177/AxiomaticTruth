import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions

/-! Arbitrary-internal-length quantifier introduction with ambient
parameters. Unlike the upstream closed-body block rule, this tracks
the remaining free names through every eigenvariable introduction.
This is used by the packed tuple proof with the vector variable
still free as an ambient parameter. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 350000

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def shiftByBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “y p. y = p”
  succ := (shiftGraph ℒₒᵣ).rew (Rew.subst ![#0,#1])

private theorem eval_shiftBy_succ (v : Fin 4 → M) :
    shiftByBlueprint.succ.val.Evalb v ↔ v 0 = shift ℒₒᵣ (v 1) := by
  have h : (shiftGraph ℒₒᵣ).val.Eval ![v 0,v 1] Empty.elim ↔ v 0 = shift ℒₒᵣ (v 1) :=
      (shift.defined (V := M) (L := ℒₒᵣ)).defined ![v 0,v 1]
  have he : (FirstOrder.Semiterm.val (L := ℒₒᵣ) v Empty.elim ∘ ![#0,#1]) =
      (![v 0,v 1] : Fin 2 → M) := by
    apply funext
    simp [Fin.forall_fin_succ]
  simpa only [shiftByBlueprint, Bounding.HierarchySymbol.Semiformula.val_rew, FirstOrder.Semiformula.eval_substs, he]
    using h

noncomputable def shiftByConstruction : PR.Construction M shiftByBlueprint where
  zero := fun v => v 0
  succ := fun _ _ ih => shift ℒₒᵣ ih
  zero_defined := .mk fun v => by simp [shiftByBlueprint]
  succ_defined := .mk eval_shiftBy_succ

noncomputable def shiftBy (k p : M) : M := shiftByConstruction.result ![p] k

noncomputable def shiftByGraph : 𝚺ᴬ₁.Semisentence 3 := shiftByBlueprint.resultDef

instance shiftBy_definable : 𝚺ᴬ₁-Function₂ (shiftBy : M → M → M) :=
  (show 𝚺ᴬ₁-Function₂ (shiftBy : M → M → M) via shiftByGraph from .mk fun v => by
    simp [shiftByGraph,shiftBy,shiftByConstruction.result_defined_iff]
    rfl).to_definable

@[simp] theorem shiftBy_zero (p : M) : shiftBy (0:M) p = p := by rw [shiftBy,PR.Construction.result_zero]; rfl
@[simp] theorem shiftBy_succ (k p : M) : shiftBy (k+1) p = shift ℒₒᵣ (shiftBy k p) := by
  rw [shiftBy,PR.Construction.result_succ]; rfl

theorem shiftBy_semiformula {n p : M} (hp : IsSemiformula ℒₒᵣ n p) (k : M) :
    IsSemiformula ℒₒᵣ n (shiftBy k p) := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simpa using hp
  case succ k ih => simpa using ih.shift

end TruthLib.RigidityArithmeticUpper.SatBlock
