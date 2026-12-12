import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions

/-! Native qVec iteration for an arbitrary model-internal cutoff. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 350000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private noncomputable def qVecByBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “y p. y = p”
  succ := (qVecGraph ℒₒᵣ).rew (Rew.subst ![#0,#1])

private theorem eval_qVecBy_succ (v : Fin 4 → M) :
    qVecByBlueprint.succ.val.Evalb v ↔ v 0 = qVec ℒₒᵣ (v 1) := by
  have h : (qVecGraph ℒₒᵣ).val.Eval ![v 0,v 1] Empty.elim ↔ v 0 = qVec ℒₒᵣ (v 1) :=
    (qVec.defined (V := M) (L := ℒₒᵣ)).defined ![v 0,v 1]
  have he : (FirstOrder.Semiterm.val (L := ℒₒᵣ) v Empty.elim ∘ ![#0,#1]) =
      (![v 0,v 1] : Fin 2 → M) := by
    apply funext
    simp [Fin.forall_fin_succ]
  simpa only [qVecByBlueprint,Bounding.HierarchySymbol.Semiformula.val_rew,
    FirstOrder.Semiformula.eval_substs,he] using h

private noncomputable def qVecByConstruction : PR.Construction M qVecByBlueprint where
  zero := fun v => v 0
  succ := fun _ _ ih => qVec ℒₒᵣ ih
  zero_defined := .mk fun v => by simp [qVecByBlueprint]
  succ_defined := .mk eval_qVecBy_succ

noncomputable def qVecBy (k w : M) : M := qVecByConstruction.result ![w] k

private noncomputable def qVecByGraph : 𝚺ᴬ₁.Semisentence 3 := qVecByBlueprint.resultDef

instance qVecBy_definable : 𝚺ᴬ₁-Function₂ (qVecBy : M → M → M) :=
  (show 𝚺ᴬ₁-Function₂ (qVecBy : M → M → M) via qVecByGraph from .mk fun v => by
    simp [qVecByGraph,qVecBy,qVecByConstruction.result_defined_iff]
    rfl).to_definable

@[simp] theorem qVecBy_zero (w : M) : qVecBy (0:M) w = w := by
  rw [qVecBy,PR.Construction.result_zero]; rfl

@[simp] theorem qVecBy_succ (k w : M) : qVecBy (k+1) w = qVec ℒₒᵣ (qVecBy k w) := by
  rw [qVecBy,PR.Construction.result_succ]; rfl

theorem qVecBy_qVec (k w : M) : qVecBy k (qVec ℒₒᵣ w) = qVecBy (k+1) w := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => rw [qVecBy_zero,qVecBy_succ,qVecBy_zero]
  case succ k ih =>
    exact (qVecBy_succ k (qVec ℒₒᵣ w)).trans
      ((congrArg (qVec ℒₒᵣ) ih).trans (qVecBy_succ (k+1) w).symm)

theorem qVecBy_typed {n m w : M} (h : IsSemitermVec ℒₒᵣ n m w) (k : M) :
    IsSemitermVec ℒₒᵣ (n+k) (m+k) (qVecBy k w) := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simpa using h
  case succ k ih => simpa [add_assoc] using ih.qVec

end TruthLib.RigidityArithmeticUpper.SatBlock
