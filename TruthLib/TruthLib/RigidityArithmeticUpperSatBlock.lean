import Foundation.FirstOrder.Arithmetic.HFS.Vec
import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.PartialTruth

/-! Native homogeneous-block input for a variable-cutoff partial truth formula.
Every iteration binds one whole coded tuple, not one old variable. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private def runBlueprint : VecRec.Blueprint 1 where
  nil := .mkSigma “y b. y = 0”
  adjoin := .mkSigma “y t v i b. (t = b ∧ y = i+1) ∨ (t ≠ b ∧ y = 0)”

private noncomputable def runConstruction : VecRec.Construction M runBlueprint where
  nil _ := 0
  adjoin w t _ i := if t=w 0 then i+1 else 0
  nil_defined := .mk fun _ => by simp [runBlueprint]
  adjoin_defined := .mk fun v => by
    by_cases h : v 1 = v 4 <;> simp [runBlueprint,h]

noncomputable def run (b v : M) : M := runConstruction.result ![b] v

def runGraph : 𝚺ᴬ₁.Semisentence 3 :=
  runBlueprint.resultDef.rew (Rew.subst ![#0,#2,#1])

theorem runGraph_iff (i b v : M) :
    runGraph.val.Eval ![i,b,v] Empty.elim ↔ i = run b v := by
  simpa [runGraph,run,Matrix.constant_eq_singleton] using (runConstruction (M := M)).eval_resultDef ![i,v,b]

instance run.definable : 𝚺ᴬ₁-Function₂ (run : M → M → M) :=
  (show 𝚺ᴬ₁-Function₂ (run : M → M → M) via runGraph from .mk fun v => by
    have h : (![v 0,v 1,v 2] : Fin 3 → M) = v := by apply funext; simp [Fin.forall_fin_succ]
    rw [←h]
    exact runGraph_iff (v 0) (v 1) (v 2)).to_definable

@[simp] theorem run_nil (b : M) : run b (0:M) = 0 := by simp [run,runConstruction]
@[simp] theorem run_cons (b t v : M) : run b (t ∷ v) = if t=b then run b v+1 else 0 := by
  simp [run,runConstruction]

theorem run_bound (b v : M) : run b v ≤ len v := by
  induction v using adjoin_ISigma1.sigma1_succ_induction
  · definability
  · simp
  case adjoin t v ih =>
    by_cases h : t=b <;> simp [h,ih]

theorem run_initial (b v i : M) (hi : i < run b v) : v.[i] = b := by
  suffices ∀ v i : M, i < run b v → v.[i] = b from this v i hi
  apply adjoin_ISigma1.pi1_succ_induction
  · definability
  · simp
  · intro t v ih i hi
    by_cases h : t=b
    · rcases zero_or_succ i with rfl|⟨i,rfl⟩
      · simp [h]
      · simpa using ih i (by simpa [h] using hi)
    · simp [h] at hi

theorem run_boundary (b v : M) (h : run b v < len v) : v.[run b v] ≠ b := by
  suffices ∀ v : M, run b v < len v → v.[run b v] ≠ b from this v h
  apply adjoin_ISigma1.pi1_succ_induction
  · definability
  · simp
  · intro t v ih hl
    by_cases h : t=b
    · simpa [h] using ih (by simpa [h] using hl)
    · simp [h]

private def appendBlueprint : VecRec.Blueprint 1 where
  nil := .mkSigma “y r. y = r”
  adjoin := .mkSigma “y t v i r. !adjoinDef y t i”

private noncomputable def appendConstruction : VecRec.Construction M appendBlueprint where
  nil w := w 0
  adjoin _ t _ i := t ∷ i
  nil_defined := .mk fun _ => by simp [appendBlueprint]
  adjoin_defined := .mk fun _ => by simp [appendBlueprint]

noncomputable def append (u e : M) : M := appendConstruction.result ![e] u

def appendGraph : 𝚺ᴬ₁.Semisentence 3 := appendBlueprint.resultDef

theorem appendGraph_iff (r u e : M) :
    appendGraph.val.Eval ![r,u,e] Empty.elim ↔ r = append u e := by
  simpa [appendGraph,append,Matrix.constant_eq_singleton] using (appendConstruction (M := M)).eval_resultDef ![r,u,e]

instance append.definable : 𝚺ᴬ₁-Function₂ (append : M → M → M) :=
  (show 𝚺ᴬ₁-Function₂ (append : M → M → M) via appendGraph from .mk fun v => by
    have h : (![v 0,v 1,v 2] : Fin 3 → M) = v := by apply funext; simp [Fin.forall_fin_succ]
    rw [←h]
    exact appendGraph_iff (v 0) (v 1) (v 2)).to_definable

@[simp] theorem append_nil (e : M) : append (0:M) e = e := by simp [append,appendConstruction]
@[simp] theorem append_cons (t u e : M) : append (t ∷ u) e = t ∷ append u e := by
  simp [append,appendConstruction]

theorem append_len (u e : M) : len (append u e) = len u+len e := by
  induction u using adjoin_ISigma1.sigma1_succ_induction
  · definability
  · simp
  case adjoin t u ih =>
    simp [ih,add_right_comm]

theorem append_nth_new (u e i : M) (hi : i < len u) : (append u e).[i] = u.[i] := by
  suffices ∀ u i : M, i < len u → (append u e).[i] = u.[i] from this u i hi
  apply adjoin_ISigma1.pi1_succ_induction
  · definability
  · simp
  · intro t u ih i hi
    rcases zero_or_succ i with rfl | ⟨i,rfl⟩
    · simp
    · simpa using ih i (by simpa using hi)

theorem append_nth_old (u e i : M) : (append u e).[len u+i] = e.[i] := by
  induction u using adjoin_ISigma1.sigma1_succ_induction
  · definability
  · simp
  case adjoin t u ih =>
    simpa [add_right_comm (len u) 1 i] using ih

/-- A single coded block transition. The chosen datum is a tuple whose
internal length is exactly the initial run; its order is that of de
Bruijn values, inner first. The other inputs are not recoded. -/
def Transition (b v e u w z : M) : Prop :=
  len u = run b v ∧ w = takeLast v (len v-run b v) ∧ z = append u e

def transitionGraph : 𝚺ᴬ₁.Semisentence 6 := .mkSigma
  “b v e u w z. ∃ i l j, !runGraph i b v ∧ !lenDef i u ∧ !lenDef l v ∧
    !subDef j l i ∧ !takeLastDef w v j ∧ !appendGraph z u e”

theorem transitionGraph_iff (b v e u w z : M) :
    transitionGraph.val.Eval ![b,v,e,u,w,z] Empty.elim ↔ Transition b v e u w z := by
  simp [transitionGraph,runGraph_iff,appendGraph_iff,Transition]
  tauto

end TruthLib.RigidityArithmeticUpper.SatBlock
