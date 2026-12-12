import TruthLib.RigidityCompactNumeralTree
import TruthLib.RigidityPortableCompiler
import TruthLib.PortableBoundedMacro

namespace TruthLib.RigidityCompactLiteral
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ATPortableBounded TruthLib.RigidityPortableBounded TruthLib.RigidityFullReflection
set_option linter.unusedSimpArgs false

def portableLeaf (φ : 𝚺ᴬ₀.Semisentence n) : MacroFormula n :=
  .atom ((portableOf φ.val).getD (.neg (.eq .zero .zero)))

theorem portableLeaf_exact (φ : 𝚺ᴬ₀.Semisentence n) (V : Type) [ORingStructure V] (e : Fin n → V) :
    (portableLeaf φ).holds e ↔ V ⊧/e φ.val := by
  obtain ⟨f,ef,hf⟩ := portableOf_exact (Bounding.Hierarchy.zero_iff_bounded.mp φ.sigma_prop)
  simpa [portableLeaf,MacroFormula.holds,ef] using hf V e

def portableNat : Nat → ATPortableBounded.Term n
  | 0 => .zero
  | 1 => .one
  | n+2 => .add (portableNat (n+1)) .one

theorem portableNat_val {V : Type} [ORingStructure V] (e : Fin n → V) (k : Nat) :
    (portableNat k).val e = ORingStructure.numeral k := by
  induction k with
  | zero => rfl
  | succ k ih => cases k <;> simp_all [portableNat,ATPortableBounded.Term.val,ORingStructure.numeral]

local notation "v" i => ATPortableBounded.Term.var i

/-- Compile before expanding the binder substitutions. Every reference to
a previously defined graph binds only its explicit tuple of variables. -/
def CodePlan.portableGraph : CodePlan → MacroFormula 2
  | .lit n => .atom (.eq (v 1) (portableNat n))
  | .succ a => .exLt (v 0) (.conj (.call a.portableGraph ![v 1,v 0])
      (.atom (.eq (v 2) (.add (v 0) .one))))
  | .pair a b => .exLt (v 0) (.exLt (v 1) (.conj (.call a.portableGraph ![v 2,v 1])
      (.conj (.call b.portableGraph ![v 2,v 0]) (.call (portableLeaf pairDef) ![v 3,v 1,v 0]))))
  | .numeralCode a => .exLt (v 0) (.exLt (v 1) (.conj (.call a.portableGraph ![v 2,v 1])
      (.call (portableLeaf nativeNumeralCertificate) ![v 0,v 1,v 3])))

private theorem extend2 {M : Type} (x a b : M) :
    (Fin.cases x ![a,b] : Fin 3 → M) = ![x,a,b] := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem extend3 {M : Type} (x a b c : M) :
    (Fin.cases x ![a,b,c] : Fin 4 → M) = ![x,a,b,c] := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem arg2 {M : Type} [ORingStructure M] (e : Fin n → M)
    (a b : ATPortableBounded.Term n) :
    (fun i => (![a,b] i).val e) = ![a.val e,b.val e] := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases with | zero => rfl | succ q => exact Fin.elim0 q

private theorem arg3 {M : Type} [ORingStructure M] (e : Fin n → M)
    (a b c : ATPortableBounded.Term n) :
    (fun i => (![a,b,c] i).val e) = ![a.val e,b.val e,c.val e] := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ z => cases z using Fin.cases with | zero => rfl | succ q => exact Fin.elim0 q

theorem CodePlan.portableGraph_exact {V : Type} [ORingStructure V] (a : CodePlan) (K x : V) :
    a.portableGraph.holds ![K,x] ↔ V ⊧/![K,x] a.graph.val := by
  induction a generalizing x with
  | «lit» n =>
    simp [CodePlan.portableGraph,CodePlan.graph,MacroFormula.holds,Formula.holds,
      ATPortableBounded.Term.val,portableNat_val,Semiformula.Evalb,numeral_eq_natCast]
  | succ a ih =>
    simp only [Semiformula.Evalb] at ih
    simp [CodePlan.portableGraph,CodePlan.graph,MacroFormula.holds,Formula.holds,
      ATPortableBounded.Term.val,extend2,arg2,arg3,ih,Semiformula.Evalb,Matrix.comp_vecCons',
      Matrix.constant_eq_singleton,Function.comp_def]
    rfl
  | pair a b ha hb =>
    simp only [Semiformula.Evalb] at ha hb
    simp [CodePlan.portableGraph,CodePlan.graph,MacroFormula.holds,Formula.holds,
      ATPortableBounded.Term.val,extend2,extend3,arg2,arg3,ha,hb,portableLeaf_exact,
      Semiformula.Evalb,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]
  | numeralCode a ih =>
    simp only [Semiformula.Evalb] at ih
    simp [CodePlan.portableGraph,CodePlan.graph,MacroFormula.holds,Formula.holds,
      ATPortableBounded.Term.val,extend2,extend3,arg2,arg3,ih,portableLeaf_exact,
      Semiformula.Evalb,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]

#print axioms CodePlan.portableGraph_exact
end TruthLib.RigidityCompactLiteral
