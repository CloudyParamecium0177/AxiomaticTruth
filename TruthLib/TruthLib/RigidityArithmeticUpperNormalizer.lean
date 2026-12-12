import TruthLib.RigidityArithmeticUpperNormalizerData

/-! A native arithmetic recursion over entire formulas. The recursion
parameter is the ambient arity, increased under either quantifier.
Every state records a Σ-first and Π-first candidate. Individual bounded
subformulas are kept literal. The present file checks the native
recursion and constructor equations, not yet its simultaneous invariant. -/
namespace TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.SigmaStarSeed
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def favorBounded (p r : M) : M := by
  classical exact if IsBounded p then leaf p else r

noncomputable def favorBoundedGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “z p r. (!(isBounded).sigma p ∧ !leafGraph z p) ∨ (¬!(isBounded).pi p ∧ z = r)”

theorem favorBoundedGraph_iff (z p r : M) :
    favorBoundedGraph.val.Eval ![z,p,r] Empty.elim ↔ z = favorBounded p r := by
  have h (b : M) : isBounded.sigma.val.Eval ![b] Empty.elim ↔ IsBounded b :=
    (IsBounded.defined (V := M)).iff_delta_sigma
  have hp (b : M) : isBounded.pi.val.Eval ![b] Empty.elim ↔ IsBounded b :=
    (IsBounded.defined (V := M)).iff_delta_pi
  by_cases hb : IsBounded p <;> simp [favorBoundedGraph,leafGraph_iff,favorBounded,h,hp,hb]

private noncomputable def compilerBlueprint : UformulaRec1.Blueprint where
  rel := .mkSigma “z n a b v. ∃ p, !qqRelDef p a b v ∧ !leafGraph z p”
  nrel := .mkSigma “z n a b v. ∃ p, !qqNRelDef p a b v ∧ !leafGraph z p”
  verum := .mkSigma “z n. ∃ p, !qqVerumDef p ∧ !leafGraph z p”
  falsum := .mkSigma “z n. ∃ p, !qqFalsumDef p ∧ !leafGraph z p”
  and := .mkSigma “z n p q a b. ∃ r u, !qqAndDef r p q ∧ !(joinsGraph true) u n a b ∧ !favorBoundedGraph z r u”
  or := .mkSigma “z n p q a b. ∃ r u, !qqOrDef r p q ∧ !(joinsGraph false) u n a b ∧ !favorBoundedGraph z r u”
  all := .mkSigma “z n p v. ∃ a r u, !nthDef a v 0 ∧ !qqAllDef r p ∧ !bindPiGraph u n a ∧ !favorBoundedGraph z r u”
  exs := .mkSigma “z n p v. ∃ a r u, !nthDef a v 0 ∧ !qqExsDef r p ∧ !bindSigGraph u n a ∧ !favorBoundedGraph z r u”
  allChanges := .mkSigma “y n i. y = n+1”
  exsChanges := .mkSigma “y n i. y = n+1”

private noncomputable def compilerConstruction : UformulaRec1.Construction M compilerBlueprint where
  rel _ a b v := leaf (^rel a b v)
  nrel _ a b v := leaf (^nrel a b v)
  verum _ := leaf (^⊤)
  falsum _ := leaf (^⊥)
  and n p q a b := favorBounded (p ^⋏ q) (joins true n a b)
  or n p q a b := favorBounded (p ^⋎ q) (joins false n a b)
  all n p v := favorBounded (^∀ p) (bindPi n v.[0])
  exs n p v := favorBounded (^∃ p) (bindSig n v.[0])
  allChanges n _ := n+1
  exsChanges n _ := n+1
  rel_defined := .mk fun v => by simp [compilerBlueprint,leafGraph_iff]
  nrel_defined := .mk fun v => by simp [compilerBlueprint,leafGraph_iff]
  verum_defined := .mk fun v => by simp [compilerBlueprint,leafGraph_iff]
  falsum_defined := .mk fun v => by simp [compilerBlueprint,leafGraph_iff]
  and_defined := .mk fun v => by simp [compilerBlueprint,joinsGraph_iff,favorBoundedGraph_iff]
  or_defined := .mk fun v => by simp [compilerBlueprint,joinsGraph_iff,favorBoundedGraph_iff]
  all_defined := .mk fun v => by simp [compilerBlueprint,bindPiGraph_iff,favorBoundedGraph_iff]
  exs_defined := .mk fun v => by simp [compilerBlueprint,bindSigGraph_iff,favorBoundedGraph_iff]
  allChanges_defined := .mk fun v => by simp [compilerBlueprint]
  exChanges_defined := .mk fun v => by simp [compilerBlueprint]
  allChanges_monotone := fun _ => le_rfl
  exsChanges_monotone := fun _ => le_rfl

noncomputable def compile (n p : M) : M := compilerConstruction.result ℒₒᵣ n p

noncomputable def compileGraph : 𝚺ᴬ₁.Semisentence 3 := compilerBlueprint.result ℒₒᵣ

theorem compileGraph_iff (z n p : M) :
    compileGraph.val.Eval ![z,n,p] Empty.elim ↔ z = compile n p :=
  ((compilerConstruction (M := M)).result_defined (L := ℒₒᵣ)).defined ![z,n,p]

theorem compile_atom {n k r v : M} (hr : (ℒₒᵣ).IsRel k r) (hv : IsUTermVec ℒₒᵣ k v) :
    compile n (^rel k r v) = leaf (^rel k r v) := by
  rw [compile,compilerConstruction.result_rel hr hv]
  rfl

theorem compile_natom {n k r v : M} (hr : (ℒₒᵣ).IsRel k r) (hv : IsUTermVec ℒₒᵣ k v) :
    compile n (^nrel k r v) = leaf (^nrel k r v) := by
  rw [compile,compilerConstruction.result_nrel hr hv]
  rfl

@[simp] theorem compile_verum (n : M) : compile n (^⊤) = leaf (^⊤) := by simp [compile,compilerConstruction]
@[simp] theorem compile_falsum (n : M) : compile n (^⊥) = leaf (^⊥) := by simp [compile,compilerConstruction]

theorem compile_and {n p q : M} (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) :
    compile n (p ^⋏ q) = favorBounded (p ^⋏ q) (joins true n (compile n p) (compile n q)) := by
  simp only [compile,compilerConstruction.result_and hp hq]
  rfl

theorem compile_or {n p q : M} (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) :
    compile n (p ^⋎ q) = favorBounded (p ^⋎ q) (joins false n (compile n p) (compile n q)) := by
  simp only [compile,compilerConstruction.result_or hp hq]
  rfl

theorem compile_all {n p : M} (hp : IsUFormula ℒₒᵣ p) :
    compile n (^∀ p) = favorBounded (^∀ p) (bindPi n (compile (n+1) p)) := by
  simp only [compile,compilerConstruction.result_all hp rfl]
  simp [compilerConstruction]

theorem compile_exs {n p : M} (hp : IsUFormula ℒₒᵣ p) :
    compile n (^∃ p) = favorBounded (^∃ p) (bindSig n (compile (n+1) p)) := by
  simp only [compile,compilerConstruction.result_exs hp rfl]
  simp [compilerConstruction]

theorem compile_bounded {n p : M} (hu : IsSemiformula ℒₒᵣ n p) (hb : IsBounded p) :
    compile n p = leaf p := by
  rcases IsSemiformula.case_iff.mp hu with ⟨k,r,v,hr,hv,rfl⟩ | ⟨k,r,v,hr,hv,rfl⟩ | rfl | rfl |
    ⟨p,q,hp,hq,rfl⟩ | ⟨p,q,hp,hq,rfl⟩ | ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
  · exact compile_atom hr hv.isUTerm
  · exact compile_natom hr hv.isUTerm
  · simp
  · simp
  · simp [compile_and hp.isUFormula hq.isUFormula,favorBounded,hb]
  · simp [compile_or hp.isUFormula hq.isUFormula,favorBounded,hb]
  · simp [compile_all hp.isUFormula,favorBounded,hb]
  · simp [compile_exs hp.isUFormula,favorBounded,hb]

/-- The original predecessor disjunction is not unrolled into a
meta-level finite example.  The full compiler preserves its exact
bounded matrix code for each internal stage, including nonstandard b. -/
theorem compile_predecessorDisj (b : M) :
    compile 1 (predecessorDisj b) = leaf (predecessorDisj b) :=
  compile_bounded (predecessorDisj_wellFormed b) (predecessorDisj_bounded b)

end TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
