import TruthLib.RigidityArithmeticUpperPrefixCanonical
import TruthLib.RigidityArithmeticUpperPrefixCutPolarity

/-! Standard arithmetic graph formulas for the native prenex operations.
These connect the previous model-correct code functions to
UformulaRec1.Construction, rather than using an arbitrary definability
assertion or adding arithmetic parameters. -/
namespace TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def scheduleGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “o v w. ∃ l r z x, !lenDef l v ∧ !lenDef r w ∧
    !stageGraph z v w (l+r) ∧ !pi₂Def x z ∧ !pi₂Def o x”

theorem scheduleGraph_iff (o v w : M) :
    scheduleGraph.val.Eval ![o,v,w] Empty.elim ↔ o = schedule v w := by
  simp [Matrix.comp_vecCons'',scheduleGraph,stageGraph_iff,schedule,output]

private theorem substGraph_iff (y e p : M) :
    (substsGraph ℒₒᵣ).val.Eval ![y,e,p] Empty.elim ↔ y = subst ℒₒᵣ e p :=
  (subst.defined (L := ℒₒᵣ) (V := M)).defined ![y,e,p]

noncomputable def leftBodyGraph : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “y v w n p. ∃ o l e, !scheduleGraph o v w ∧ !lenDef l v ∧
    !embeddingVectorGraph e o 0 l (l+n) ∧ !(substsGraph ℒₒᵣ) y e p”

noncomputable def rightBodyGraph : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “y v w n p. ∃ o l r e, !scheduleGraph o v w ∧ !lenDef l v ∧ !lenDef r w ∧
    !embeddingVectorGraph e o l r (r+n) ∧ !(substsGraph ℒₒᵣ) y e p”

theorem leftBodyGraph_iff (y v w n p : M) :
    leftBodyGraph.val.Eval ![y,v,w,n,p] Empty.elim ↔ y = leftBody v w n p := by
  simp [Matrix.comp_vecCons'',leftBodyGraph,scheduleGraph_iff,embeddingVectorGraph_iff,leftBody]

theorem rightBodyGraph_iff (y v w n p : M) :
    rightBodyGraph.val.Eval ![y,v,w,n,p] Empty.elim ↔ y = rightBody v w n p := by
  simp [Matrix.comp_vecCons'',rightBodyGraph,scheduleGraph_iff,embeddingVectorGraph_iff,rightBody]

noncomputable def joinData (d : Bool) (v w n p q : M) : M :=
  ⟪tags (schedule v w),mergeBody d v w n p q⟫

noncomputable def joinDataGraph (d : Bool) : 𝚺ᴬ₁.Semisentence 6 :=
  let op := if d then qqAndDef else qqOrDef
  .mkSigma “z v w n p q. ∃ o t p' q' b,
    !scheduleGraph o v w ∧ !tagsGraph t o ∧ !leftBodyGraph p' v w n p ∧
    !rightBodyGraph q' v w n q ∧ !op b p' q' ∧ !pairDef z t b”

theorem joinDataGraph_iff (d : Bool) (z v w n p q : M) :
    (joinDataGraph d).val.Eval ![z,v,w,n,p,q] Empty.elim ↔ z = joinData d v w n p q := by
  cases d <;>
    simp [Matrix.comp_vecCons'',joinDataGraph,scheduleGraph_iff,tagsGraph_iff,leftBodyGraph_iff,rightBodyGraph_iff,
      joinData,mergeBody]

noncomputable def canonData (v n p : M) : M := joinData true (dummy M) v n (^⊤) p

noncomputable def canonDataGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “z v n p. ∃ d t, !adjoinDef d 0 0 ∧ !qqVerumDef t ∧ !(joinDataGraph true) z d v n t p”

theorem canonDataGraph_iff (z v n p : M) :
    canonDataGraph.val.Eval ![z,v,n,p] Empty.elim ↔ z = canonData v n p := by
  simp [Matrix.comp_vecCons'',canonDataGraph,joinDataGraph_iff,canonData,dummy]

private theorem negGraph_iff (z p : M) :
    (negGraph ℒₒᵣ).val.Eval ![z,p] Empty.elim ↔ z = neg ℒₒᵣ p :=
  (neg.defined (L := ℒₒᵣ) (V := M)).defined ![z,p]

noncomputable def dualData (v p : M) : M := ⟪flip v,neg ℒₒᵣ p⟫

noncomputable def dualDataGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “z v p. ∃ v' p', !flipGraph v' v ∧ !(negGraph ℒₒᵣ) p' p ∧ !pairDef z v' p'”

theorem dualDataGraph_iff (z v p : M) :
    dualDataGraph.val.Eval ![z,v,p] Empty.elim ↔ z = dualData v p := by
  simp [Matrix.comp_vecCons'',dualDataGraph,flipGraph_iff,dualData]

end TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
