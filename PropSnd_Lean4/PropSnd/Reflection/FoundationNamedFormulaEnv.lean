import PropSnd.Reflection.FoundationEnvTerms
import Foundation.FirstOrder.Bootstrapping.Syntax.Formula.Functions
import PropSnd.Reflection.GlobalNamedGuard
import Foundation.FirstOrder.Bootstrapping.Syntax.Formula.Basic

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- A temporary variable used under the next binder. Its name is distinct
from the order guard, odd free names, and all final binder names. -/
noncomputable def foundationEnvTemp (w : V) : V := 4*len w+2

/-- Prepend the temporary variable term before traversing a binder body. -/
noncomputable def foundationEnvPush (w : V) : V :=
  Code.variableTerm (foundationEnvTemp w) ∷ w

/-- Final binder names depend on the unaltered logical skeleton. -/
noncomputable def foundationEnvBinder (p : V) : V := (formulaComplexity ℒₒᵣ p + 1)*4

private def replacementP : Program :=
  .replace (.fst .arg) (.fst (.snd .arg)) (.snd (.snd .arg))

/-- Rename the next binder's temporary free occurrences, stopping at shadowed
names. No semantic soundness of this rewrite is assumed by the code. -/
noncomputable def foundationEnvRename (w p a : V) : V :=
  Code.replace (foundationEnvTemp w) (Code.variableTerm (foundationEnvBinder p)) a

private noncomputable def envRenameGraph : 𝚺₁.Semisentence 4 :=
  .mkSigma “y w p a. ∃ l c s r,
    !lenDef l w ∧ !(formulaComplexityGraph ℒₒᵣ) c p ∧
    !pairDef s (((c+1)*4)*4+1) a ∧ !pairDef r (4*l+2) s ∧ !replacementP.graph y r”

private instance envRename_defined : 𝚺₁-Function₃
    (foundationEnvRename : V → V → V → V) via envRenameGraph :=
  .mk fun v => by
    simp [envRenameGraph, foundationEnvRename, foundationEnvTemp, foundationEnvBinder,
      Code.variableTerm, (Program.impl replacementP).spec.iff]
    rfl

private def envPushGraph : 𝚺₁.Semisentence 2 :=
  .mkSigma “y w. ∃ l, !lenDef l w ∧ !adjoinDef y ((4*l+2)*4+1) w”

private instance envPush_defined : 𝚺₁-Function₁
    (foundationEnvPush : V → V) via envPushGraph :=
  .mk fun v => by simp [envPushGraph, foundationEnvPush, foundationEnvTemp, Code.variableTerm]

/-- Relational atoms are decoded in the supplied bound-variable environment. -/
private noncomputable def envAtom (d R w : V) : V :=
  let t := foundationEnvTerm d w.[0]
  let u := foundationEnvTerm d w.[1]
  if R = 0 then Code.eqn t u else guardLess 0 t u

private noncomputable def envAtomGraph : 𝚺₁.Semisentence 4 :=
  .mkSigma “y d R w.
    ∃ a b t u, !nthDef a w 0 ∧ !nthDef b w 1 ∧
      !foundationEnvTermGraph t d a ∧ !foundationEnvTermGraph u d b ∧
      ((R = 0 ∧ ∃ p, !pairDef p t u ∧ y = p*4) ∨
       (R ≠ 0 ∧ ∃ p q r, !pairDef p t (4+2) ∧ !pairDef q (p*4+3) u ∧
         !pairDef r 0 ((q*4)*4+1) ∧ y = (r*4+3)*4+1))”

private instance envAtom_defined : 𝚺₁-Function₃ (envAtom : V → V → V → V) via envAtomGraph :=
  .mk fun v => by
    by_cases h : v 2 = 0 <;>
      simp [envAtomGraph, envAtom, h, guardLess, Code.eqn, Code.exQ, Code.neg, Code.allQ, Code.add, Code.succ, Code.variableTerm]

private noncomputable def envFormulaBlueprint : UformulaRec1.Blueprint where
  rel := .mkSigma “y d k R w. !envAtomGraph y d R w”
  nrel := .mkSigma “y d k R w. ∃ z, !envAtomGraph z d R w ∧ y = z*4+1”
  verum := .mkSigma “y d. ∃ z, !pairDef z 0 0 ∧ y = z*4”
  falsum := .mkSigma “y d. ∃ z, !pairDef z 0 0 ∧ y = (z*4)*4+1”
  and := .mkSigma “y d p q a b. ∃ z, !pairDef z a b ∧ y = z*4+2”
  or := .mkSigma “y d p q a b. ∃ z, !pairDef z (a*4+1) (b*4+1) ∧ y = (z*4+2)*4+1”
  all := .mkSigma “y w p a. ∃ c b z, !(formulaComplexityGraph ℒₒᵣ) c p ∧
    !envRenameGraph b w p a ∧ !pairDef z ((c+1)*4) b ∧ y = z*4+3”
  ex := .mkSigma “y w p a. ∃ c b z, !(formulaComplexityGraph ℒₒᵣ) c p ∧
    !envRenameGraph b w p a ∧ !pairDef z ((c+1)*4) (b*4+1) ∧ y = (z*4+3)*4+1”
  allChanges := envPushGraph
  exChanges := envPushGraph

private noncomputable def envFormulaConstruction : UformulaRec1.Construction V envFormulaBlueprint where
  rel d _ R w := envAtom d R w
  nrel d _ R w := Code.neg (envAtom d R w)
  verum _ := Code.eqn 0 0
  falsum _ := Code.neg (Code.eqn 0 0)
  and _ _ _ p q := Code.and p q
  or _ _ _ p q := Code.or p q
  all w p a := Code.allQ (foundationEnvBinder p) (foundationEnvRename w p a)
  ex w p a := Code.exQ (foundationEnvBinder p) (foundationEnvRename w p a)
  allChanges := foundationEnvPush
  exChanges := foundationEnvPush
  rel_defined := .mk fun v => by simp [envFormulaBlueprint]
  nrel_defined := .mk fun v => by simp [envFormulaBlueprint, Code.neg]
  verum_defined := .mk fun v => by simp [envFormulaBlueprint, Code.eqn]
  falsum_defined := .mk fun v => by simp [envFormulaBlueprint, Code.eqn, Code.neg]
  and_defined := .mk fun v => by simp [envFormulaBlueprint, Code.and]
  or_defined := .mk fun v => by simp [envFormulaBlueprint, Code.conn, PropSnd.Sequent.Connectives.or, Code.and, Code.neg]
  all_defined := .mk fun v => by simp [envFormulaBlueprint, foundationEnvBinder, Code.allQ]
  ex_defined := .mk fun v => by simp [envFormulaBlueprint, foundationEnvBinder, Code.exQ, Code.allQ, Code.neg]
  allChanges_defined := envPush_defined
  exChanges_defined := envPush_defined

/-- Arithmetic decoding for all internal Foundation NNF formula codes. Its
logical equations are asserted only on well-formed inputs. -/
noncomputable def foundationEnvFormula (d p : V) : V :=
  envFormulaConstruction.result ℒₒᵣ d p

noncomputable def foundationEnvFormulaGraph : 𝚺₁.Semisentence 3 :=
  envFormulaBlueprint.result ℒₒᵣ

instance foundationEnvFormula_defined : 𝚺₁-Function₂ (foundationEnvFormula : V → V → V)
    via foundationEnvFormulaGraph :=
  envFormulaConstruction.result_defined

instance foundationEnvFormula_definable : 𝚺₁-Function₂ (foundationEnvFormula : V → V → V) :=
  foundationEnvFormula_defined.to_definable

theorem foundationEnvFormula_rel (d : V) {k R w : V}
    (hR : (ℒₒᵣ).IsRel k R) (hw : IsUTermVec ℒₒᵣ k w) :
    foundationEnvFormula d (^rel k R w) =
      (if R = 0 then Code.eqn (foundationEnvTerm d w.[0]) (foundationEnvTerm d w.[1])
      else guardLess 0 (foundationEnvTerm d w.[0]) (foundationEnvTerm d w.[1])) := by
  simp [foundationEnvFormula, hR, hw, envFormulaConstruction, envAtom]

theorem foundationEnvFormula_nrel (d : V) {k R w : V}
    (hR : (ℒₒᵣ).IsRel k R) (hw : IsUTermVec ℒₒᵣ k w) :
    foundationEnvFormula d (^nrel k R w) =
      Code.neg (if R = 0 then Code.eqn (foundationEnvTerm d w.[0]) (foundationEnvTerm d w.[1])
      else guardLess 0 (foundationEnvTerm d w.[0]) (foundationEnvTerm d w.[1])) := by
  simp [foundationEnvFormula, hR, hw, envFormulaConstruction, envAtom]

@[simp] theorem foundationEnvFormula_verum (d : V) :
    foundationEnvFormula d (^⊤ : V) = Code.eqn 0 0 := by
  simp [foundationEnvFormula, envFormulaConstruction]

@[simp] theorem foundationEnvFormula_falsum (d : V) :
    foundationEnvFormula d (^⊥ : V) = Code.neg (Code.eqn 0 0) := by
  simp [foundationEnvFormula, envFormulaConstruction]

@[simp] theorem foundationEnvFormula_and (d : V) {p q : V}
    (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) :
    foundationEnvFormula d (p ^⋏ q) = Code.and (foundationEnvFormula d p) (foundationEnvFormula d q) := by
  simp [foundationEnvFormula, hp, hq, envFormulaConstruction]

@[simp] theorem foundationEnvFormula_or (d : V) {p q : V}
    (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) :
    foundationEnvFormula d (p ^⋎ q) = Code.or (foundationEnvFormula d p) (foundationEnvFormula d q) := by
  simp [foundationEnvFormula, hp, hq, envFormulaConstruction]

@[simp] theorem foundationEnvFormula_all (d : V) {p : V}
    (hp : IsUFormula ℒₒᵣ p) :
    foundationEnvFormula d (^∀ p) = Code.allQ (foundationEnvBinder p) (foundationEnvRename d p (foundationEnvFormula (foundationEnvPush d) p)) := by
  simp [foundationEnvFormula, hp, envFormulaConstruction]

@[simp] theorem foundationEnvFormula_ex (d : V) {p : V}
    (hp : IsUFormula ℒₒᵣ p) :
    foundationEnvFormula d (^∃ p) = Code.exQ (foundationEnvBinder p) (foundationEnvRename d p (foundationEnvFormula (foundationEnvPush d) p)) := by
  simp [foundationEnvFormula, hp, envFormulaConstruction]

end PropSnd.Reflection
