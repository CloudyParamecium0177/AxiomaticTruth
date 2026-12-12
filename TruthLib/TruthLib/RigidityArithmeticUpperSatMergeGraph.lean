import TruthLib.RigidityArithmeticUpperSatMergeStep

/-! Standard arithmetic formulas for the exact target-side merger
invariant, for use in the source's expanded induction. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def projectBoundGraph : ArithmeticSemisentence 5 :=
  “r o off k u. ∃ w, !embeddingVectorGraph w o off k k ∧ !termValVecGraph r u k w”

theorem eval_projectBoundGraph (r o off k u : M) :
    projectBoundGraph.Eval ![r,o,off,k,u] Empty.elim ↔ r = projectBound o off k u := by
  simp [projectBoundGraph,projectBound,embeddingVectorGraph_iff,Matrix.comp_vecCons'']

noncomputable def projectLeftGraph : ArithmeticSemisentence 4 :=
  “r v w u. ∃ o k, !scheduleGraph o v w ∧ !lenDef k v ∧ !projectBoundGraph r o 0 k u”

noncomputable def projectRightGraph : ArithmeticSemisentence 4 :=
  “r v w u. ∃ o k l, !scheduleGraph o v w ∧ !lenDef k v ∧ !lenDef l w ∧ !projectBoundGraph r o k l u”

theorem eval_projectLeftGraph (r v w u : M) :
    projectLeftGraph.Eval ![r,v,w,u] Empty.elim ↔ r = projectLeft v w u := by
  simp [projectLeftGraph,projectLeft,eval_projectBoundGraph,scheduleGraph_iff,Matrix.comp_vecCons'']

theorem eval_projectRightGraph (r v w u : M) :
    projectRightGraph.Eval ![r,v,w,u] Empty.elim ↔ r = projectRight v w u := by
  simp [projectRightGraph,projectRight,eval_projectBoundGraph,scheduleGraph_iff,Matrix.comp_vecCons'']

noncomputable def truthOpFormula (meet : Bool) : ArithmeticSemisentence 4 :=
  if meet then “f g p q. !boundedSatisfied.sigma f p ∧ !boundedSatisfied.sigma g q”
  else “f g p q. !boundedSatisfied.sigma f p ∨ !boundedSatisfied.sigma g q”

theorem eval_truthOpFormula (meet : Bool) (f g p q : M) :
    (truthOpFormula meet).Eval ![f,g,p,q] Empty.elim ↔
      TruthOp meet (BoundedSatisfied f p) (BoundedSatisfied g q) := by
  have hb (e p : M) :
      boundedSatisfied.sigma.val.Eval ![e,p] Empty.elim ↔ BoundedSatisfied e p :=
    (BoundedSatisfied.defined (V := M)).iff_delta_sigma
  cases meet <;> simp [truthOpFormula,TruthOp,hb]

noncomputable def matrixMergeAgreeFormula (meet : Bool) : ArithmeticSemisentence 8 :=
  “v w e f g r p q. ∀ t n m, !lenDef n v ∧ !lenDef m w ∧ !lenDef (n+m) t →
    ∃ u l a b c, !projectLeftGraph u v w t ∧ !projectRightGraph l v w t ∧
      !appendGraph a u f ∧ !appendGraph b l g ∧ !appendGraph c t e ∧
      (!boundedSatisfied.sigma c r ↔ !(truthOpFormula meet) a b p q)”

theorem eval_matrixMergeAgreeFormula (meet : Bool) (v w e f g r p q : M) :
    (matrixMergeAgreeFormula meet).Eval ![v,w,e,f,g,r,p,q] Empty.elim ↔
      MatrixMergeAgree meet v w e f g r p q := by
  have hb (e p : M) :
      boundedSatisfied.sigma.val.Eval ![e,p] Empty.elim ↔ BoundedSatisfied e p :=
    (BoundedSatisfied.defined (V := M)).iff_delta_sigma
  simp [matrixMergeAgreeFormula,Matrix.comp_vecCons'',eval_projectLeftGraph,eval_projectRightGraph,
    appendGraph_iff,hb,eval_truthOpFormula,MatrixMergeAgree]
  constructor <;> intro h t ht <;> exact h t ht.symm

noncomputable def phaseAdmittedFormula (sig : Bool) : ArithmeticSemisentence 2 :=
  let b : ℕ := if sig then 0 else 1
  “a v. ∃ n c, !lenDef n v ∧ !blocksGraph c v ∧ c ≤ a ∧
    (v = 0 ∨ !nthDef ↑b v 0) ∧ (∀ i < n, !nthDef 0 v i ∨ !nthDef 1 v i)”

theorem eval_phaseAdmittedFormula (sig : Bool) (a v : M) :
    (phaseAdmittedFormula sig).Eval ![a,v] Empty.elim ↔
      PhaseAdmitted (if sig then 0 else 1) a v := by
  cases sig <;> simp [phaseAdmittedFormula,PhaseAdmitted,Bits,blocks_graph_iff,
    Arithmetic.numeral_eq_natCast_app]
  all_goals
    constructor
    · rintro ⟨h1,h2,h3⟩
      exact ⟨fun i hi => (h3 i hi).imp Eq.symm Eq.symm,h2.imp id Eq.symm,h1⟩
    · rintro ⟨h1,h2,h3⟩
      exact ⟨h3,h2.imp id Eq.symm,fun i hi => (h1 i hi).imp Eq.symm Eq.symm⟩

noncomputable def guardMergeFormula (meet sig : Bool) : ArithmeticSemisentence 10 :=
  “c o v w e f g r p q. (∃ s, !scheduleGraph s v w ∧ !tagsGraph o s) ∧
    !(phaseAdmittedFormula sig) c v ∧ !(phaseAdmittedFormula sig) c w ∧
    !(matrixMergeAgreeFormula meet) v w e f g r p q”

theorem eval_guardMergeFormula (meet sig : Bool) (c o v w e f g r p q : M) :
    (guardMergeFormula meet sig).Evalb ![c,o,v,w,e,f,g,r,p,q] ↔
      o = tags (schedule v w) ∧ PhaseAdmitted (if sig then 0 else 1) c v ∧
      PhaseAdmitted (if sig then 0 else 1) c w ∧ MatrixMergeAgree meet v w e f g r p q := by
  simp [guardMergeFormula,scheduleGraph_iff,tagsGraph_iff,eval_phaseAdmittedFormula,
    eval_matrixMergeAgreeFormula,Matrix.comp_vecCons'']

end TruthLib.RigidityArithmeticUpper.SatBlock
