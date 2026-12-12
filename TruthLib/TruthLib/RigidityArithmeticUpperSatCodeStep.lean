import TruthLib.RigidityArithmeticUpperSatBlock
import Foundation.FirstOrder.Arithmetic.HFS.PRF
import Mathlib.Tactic.NormNum

/-! Literal native formula-code recursion indexed by an internal block
cutoff. The prefix reader consumes a full homogeneous block by one
tuple variable; its standard guard checks the tuple and computes its
new environment. The theorem here is code construction, not yet the
relative-model correctness or the source compiler wrapper. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Under the three new binders the slots are z,w,u,v,e,p. -/
noncomputable def sigmaGuard : ArithmeticSemisentence 6 :=
  “z w u v e p. !transitionGraph 0 v e u w z”

noncomputable def piGuardNeg : ArithmeticSemisentence 6 :=
  ∼(“z w u v e p. !transitionGraph 1 v e u w z” : ArithmeticSemisentence 6)

noncomputable def baseReader : ArithmeticSemisentence 3 :=
  “v e p. v = 0 ∧ !boundedSatisfied.sigma e p”

noncomputable def childArgs (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : M :=
  ?[(^#(1:M)),(^#(0:M)),(^#(5:M))]

private theorem childArgs_wellFormed :
    IsSemitermVec ℒₒᵣ (3:M) 6 (childArgs M) := by
  simp [childArgs]
  norm_num

noncomputable def sigmaStep (c p : M) : M :=
  ^∃ (^∃ (^∃ (c ^⋏ subst ℒₒᵣ (childArgs M) p)))

noncomputable def piStep (c p : M) : M :=
  ^∀ (^∀ (^∀ (c ^⋎ subst ℒₒᵣ (childArgs M) p)))

theorem sigmaStep_wellFormed {c p : M} (hc : IsSemiformula ℒₒᵣ (6:M) c)
    (h : IsSemiformula ℒₒᵣ (3:M) p) :
    IsSemiformula ℒₒᵣ 3 (sigmaStep c p) := by
  have hs := h.subst (childArgs_wellFormed (M := M))
  simp [sigmaStep,hs,hc,show (3:M)+1+1+1 = 6 by norm_num]

theorem piStep_wellFormed {c p : M} (hc : IsSemiformula ℒₒᵣ (6:M) c)
    (h : IsSemiformula ℒₒᵣ (3:M) p) :
    IsSemiformula ℒₒᵣ 3 (piStep c p) := by
  have hs := h.subst (childArgs_wellFormed (M := M))
  simp [piStep,hs,hc,show (3:M)+1+1+1 = 6 by norm_num]

noncomputable def childArgsGraph : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “w. ∃ t u v p q, !qqBvarDef t 1 ∧ !qqBvarDef u 0 ∧ !qqBvarDef v 5 ∧
    !adjoinDef p v 0 ∧ !adjoinDef q u p ∧ !adjoinDef w t q”

private theorem eval_childArgsGraph (w : M) :
    childArgsGraph.val.Eval ![w] Empty.elim ↔ w = childArgs M := by
  simp [childArgsGraph,childArgs,Arithmetic.numeral_eq_natCast_app]

noncomputable def sigmaStepGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y c p. ∃ w q d z₁ z₂, !childArgsGraph w ∧ !(substsGraph ℒₒᵣ) q w p ∧
    !qqAndDef d c q ∧ !qqExsDef z₁ d ∧ !qqExsDef z₂ z₁ ∧ !qqExsDef y z₂”

noncomputable def piStepGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y c p. ∃ w q d z₁ z₂, !childArgsGraph w ∧ !(substsGraph ℒₒᵣ) q w p ∧
    !qqOrDef d c q ∧ !qqAllDef z₁ d ∧ !qqAllDef z₂ z₁ ∧ !qqAllDef y z₂”

theorem sigmaStepGraph_iff (y c p : M) :
    sigmaStepGraph.val.Eval ![y,c,p] Empty.elim ↔ y = sigmaStep c p := by
  simp [sigmaStepGraph,sigmaStep,eval_childArgsGraph]

theorem piStepGraph_iff (y c p : M) :
    piStepGraph.val.Eval ![y,c,p] Empty.elim ↔ y = piStep c p := by
  simp [piStepGraph,piStep,eval_childArgsGraph]

theorem eval_sigmaGuard (z w u v e p : M) :
    sigmaGuard.Evalb ![z,w,u,v,e,p] ↔ Transition 0 v e u w z := by
  simp [sigmaGuard,transitionGraph_iff,Matrix.comp_vecCons'']

theorem eval_piGuardNeg (z w u v e p : M) :
    piGuardNeg.Evalb ![z,w,u,v,e,p] ↔ ¬ Transition 1 v e u w z := by
  simp [piGuardNeg,transitionGraph_iff,Matrix.comp_vecCons'']

theorem eval_baseReader (v e p : M) :
    baseReader.Evalb ![v,e,p] ↔ v=0 ∧ BoundedSatisfied e p := by
  have h : boundedSatisfied.sigma.val.Evalb ![e,p] ↔ BoundedSatisfied e p :=
    (BoundedSatisfied.defined (V := M)).iff_delta_sigma
  simp [baseReader,h]

end TruthLib.RigidityArithmeticUpper.SatBlock
