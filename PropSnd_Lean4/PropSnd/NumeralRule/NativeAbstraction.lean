import PropSnd.Arithmetic.Induction
import Foundation.FirstOrder.Bootstrapping.Syntax.Formula.Functions

/-! A bottom-up named→native compiler can insert an outer binder into a
native matrix by abstracting the selected free name. Bound names already
in the matrix do not move: the newly inserted binder is farther out than
all existing binders. Under a nested quantifier the abstraction target
is increased by one. This is an arithmetic construction on actual codes. -/
namespace PropSnd.NumeralRule.NativeAbstraction
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic
set_option maxHeartbeats 1000000
noncomputable section
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def termBlueprint : Language.TermRec.Blueprint 2 where
  bvar := .mkSigma “y z d x. !qqBvarDef y z”
  fvar := .mkSigma “y z d x. (z = x ∧ !qqBvarDef y d) ∨ (z ≠ x ∧ !qqFvarDef y z)”
  func := .mkSigma “y k f v v' d x. !qqFuncDef y k f v'”

def termConstruction : Language.TermRec.Construction V termBlueprint where
  bvar _ z := ^#z
  fvar v z := if z = v 1 then ^#(v 0) else ^&z
  func _ k f _ v' := ^func k f v'
  bvar_defined := .mk fun v => by simp [termBlueprint]
  fvar_defined := .mk fun v => by by_cases h : v 1 = v 3 <;> simp [termBlueprint,h]
  func_defined := .mk fun v => by simp [termBlueprint]

def absTerm (d x t : V) : V := termConstruction.result ℒₒᵣ ![d,x] t
def absTerms (d x k v : V) : V := termConstruction.resultVec ℒₒᵣ ![d,x] k v

def absTermGraph : 𝚺₁.Semisentence 4 :=
  (termBlueprint.result ℒₒᵣ).rew (Rew.subst ![#0,#3,#1,#2])

def absTermsGraph : 𝚺₁.Semisentence 5 :=
  (termBlueprint.resultVec ℒₒᵣ).rew (Rew.subst ![#0,#3,#4,#1,#2])

instance absTerm_defined : 𝚺₁-Function₃ (absTerm : V → V → V → V) via absTermGraph :=
  .mk fun v => by
    simpa [absTermGraph,absTerm,Matrix.comp_vecCons',Matrix.constant_eq_singleton] using
      (termConstruction (V:=V)).result_defined (L:=ℒₒᵣ) |>.defined ![v 0,v 3,v 1,v 2]

instance absTerms_defined : 𝚺₁-Function₄ (absTerms : V → V → V → V → V) via absTermsGraph :=
  .mk fun v => by
    simpa [absTermsGraph,absTerms,Matrix.comp_vecCons',Matrix.constant_eq_singleton] using
      (termConstruction (V:=V)).resultVec_defined (L:=ℒₒᵣ) |>.defined ![v 0,v 3,v 4,v 1,v 2]

@[simp] theorem absTerm_bvar (d x z : V) : absTerm d x (^#z) = ^#z := by simp [absTerm,termConstruction]

@[simp] theorem absTerm_fvar (d x z : V) :
    absTerm d x (^&z) = if z=x then ^#d else ^&z := by simp [absTerm,termConstruction]

@[simp] theorem absTerm_func (d x : V) {k f v : V} (hf : (ℒₒᵣ : Language).IsFunc k f)
    (hv : IsUTermVec ℒₒᵣ k v) :
    absTerm d x (^func k f v) = ^func k f (absTerms d x k v) := by
  simp [absTerm,absTerms,termConstruction,hf,hv]

@[simp] theorem absTerms_len (d x : V) {k v : V} (hv : IsUTermVec ℒₒᵣ k v) :
    len (absTerms d x k v)=k := termConstruction.resultVec_lh ℒₒᵣ _ hv

@[simp] theorem absTerms_nth (d x : V) {k v i : V} (hv : IsUTermVec ℒₒᵣ k v) (hi : i<k) :
    (absTerms d x k v).[i] = absTerm d x v.[i] := termConstruction.nth_resultVec ℒₒᵣ _ hv hi

def formulaBlueprint : UformulaRec1.Blueprint where
  rel := .mkSigma “y param k R v. ∃ d x, !pairDef param d x ∧
    ∃ w, !absTermsGraph w d x k v ∧ !qqRelDef y k R w”
  nrel := .mkSigma “y param k R v. ∃ d x, !pairDef param d x ∧
    ∃ w, !absTermsGraph w d x k v ∧ !qqNRelDef y k R w”
  verum := .mkSigma “y param. !qqVerumDef y”
  falsum := .mkSigma “y param. !qqFalsumDef y”
  and := .mkSigma “y param p q a b. !qqAndDef y a b”
  or := .mkSigma “y param p q a b. !qqOrDef y a b”
  all := .mkSigma “y param p a. !qqAllDef y a”
  ex := .mkSigma “y param p a. !qqExDef y a”
  allChanges := .mkSigma “y param. ∃ d x, !pairDef param d x ∧ !pairDef y (d+1) x”
  exChanges := .mkSigma “y param. ∃ d x, !pairDef param d x ∧ !pairDef y (d+1) x”

private theorem exists_pair_iff (n : V) (P : V → V → Prop) :
    (∃ d x, n=⟪d,x⟫ ∧ P d x) ↔ P (π₁ n) (π₂ n) := by
  constructor
  · rintro ⟨d,x,rfl,h⟩; simpa using h
  · exact fun h => ⟨π₁ n,π₂ n,(pair_unpair n).symm,h⟩

def formulaConstruction : UformulaRec1.Construction V formulaBlueprint where
  rel param k R v := ^rel k R (absTerms (π₁ param) (π₂ param) k v)
  nrel param k R v := ^nrel k R (absTerms (π₁ param) (π₂ param) k v)
  verum _ := ^⊤
  falsum _ := ^⊥
  and _ _ _ a b := a ^⋏ b
  or _ _ _ a b := a ^⋎ b
  all _ _ a := ^∀ a
  ex _ _ a := ^∃ a
  allChanges param := ⟪π₁ param + 1,π₂ param⟫
  exChanges param := ⟪π₁ param + 1,π₂ param⟫
  rel_defined := .mk fun v => by simp [formulaBlueprint,absTerms_defined.iff,exists_pair_iff]
  nrel_defined := .mk fun v => by simp [formulaBlueprint,absTerms_defined.iff,exists_pair_iff]
  verum_defined := .mk fun v => by simp [formulaBlueprint]
  falsum_defined := .mk fun v => by simp [formulaBlueprint]
  and_defined := .mk fun v => by simp [formulaBlueprint]
  or_defined := .mk fun v => by simp [formulaBlueprint]
  all_defined := .mk fun v => by simp [formulaBlueprint]
  ex_defined := .mk fun v => by simp [formulaBlueprint]
  allChanges_defined := .mk fun v => by simp [formulaBlueprint,exists_pair_iff]
  exChanges_defined := .mk fun v => by simp [formulaBlueprint,exists_pair_iff]

def abstractFree (d x p : V) : V := formulaConstruction.result ℒₒᵣ ⟪d,x⟫ p

def abstractFreeGraph : 𝚺₁.Semisentence 4 :=
  .mkSigma “y d x p. ∃ s, !pairDef s d x ∧ !((formulaBlueprint.result ℒₒᵣ)) y s p”

private instance result_defined : 𝚺₁-Function₂ (formulaConstruction.result ℒₒᵣ : V → V → V)
    via formulaBlueprint.result ℒₒᵣ := formulaConstruction.result_defined

instance abstractFree_defined : 𝚺₁-Function₃ (abstractFree : V → V → V → V)
    via abstractFreeGraph := .mk fun v => by
  simp [abstractFreeGraph,abstractFree,result_defined.iff]

theorem abstractFree_rel (d x : V) {k r v : V} (hr : (ℒₒᵣ : Language).IsRel k r)
    (hv : IsUTermVec ℒₒᵣ k v) :
    abstractFree d x (^rel k r v) = ^rel k r (absTerms d x k v) := by
  simp [abstractFree,formulaConstruction,hr,hv]

theorem abstractFree_nrel (d x : V) {k r v : V} (hr : (ℒₒᵣ : Language).IsRel k r)
    (hv : IsUTermVec ℒₒᵣ k v) :
    abstractFree d x (^nrel k r v) = ^nrel k r (absTerms d x k v) := by
  simp [abstractFree,formulaConstruction,hr,hv]

theorem abstractFree_all (d x : V) {p : V} (hp : IsUFormula ℒₒᵣ p) :
    abstractFree d x (^∀ p) = ^∀ (abstractFree (d+1) x p) := by
  simp [abstractFree,formulaConstruction,hp]

theorem abstractFree_ex (d x : V) {p : V} (hp : IsUFormula ℒₒᵣ p) :
    abstractFree d x (^∃ p) = ^∃ (abstractFree (d+1) x p) := by
  simp [abstractFree,formulaConstruction,hp]

instance absTerm_definable : 𝚺₁-Function₃ (absTerm : V → V → V → V) :=
  absTerm_defined.to_definable

instance abstractFree_definable : 𝚺₁-Function₃ (abstractFree : V → V → V → V) :=
  abstractFree_defined.to_definable

theorem absTerm_arity {d t : V} (x : V) (ht : IsSemiterm ℒₒᵣ d t) :
    IsSemiterm ℒₒᵣ (d+1) (absTerm d x t) := by
  apply IsSemiterm.induction (L:=ℒₒᵣ) 𝚺 ?_ ?_ ?_ ?_ t ht
  · exact (IsSemiterm.definable' (L:=ℒₒᵣ) (V:=V) 𝚺 0).comp
      (f := fun _ : Fin 1 → V => d+1) (g := fun v => absTerm d x (v 0))
      (by definability) (absTerm_definable.comp (by definability) (by definability) (by definability))
  · intro z hz; exact (by simpa using hz.trans (lt_add_one d))
  · intro z
    rw [absTerm_fvar]
    split <;> simp
  · intro k f v hf hv ih
    rw [absTerm_func d x hf hv.isUTerm,IsSemiterm.func (L:=ℒₒᵣ)]
    refine ⟨hf,(IsSemitermVec.iff (L:=ℒₒᵣ)).mpr ⟨absTerms_len d x hv.isUTerm,?_⟩⟩
    intro i hi
    rw [absTerms_nth d x hv.isUTerm hi]
    exact ih i hi

theorem absTerms_arity {d k v : V} (x : V) (hv : IsSemitermVec ℒₒᵣ k d v) :
    IsSemitermVec ℒₒᵣ k (d+1) (absTerms d x k v) :=
  (IsSemitermVec.iff (L:=ℒₒᵣ)).mpr ⟨absTerms_len d x hv.isUTerm,fun i hi => by
    rw [absTerms_nth d x hv.isUTerm hi]
    exact absTerm_arity x (hv.nth hi)⟩

theorem abstractFree_arity {d p : V} (x : V) (hp : IsSemiformula ℒₒᵣ d p) :
    IsSemiformula ℒₒᵣ (d+1) (abstractFree d x p) := by
  apply IsSemiformula.sigma1_structural_induction (L:=ℒₒᵣ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · definability
  · intro d k r v hr hv
    rw [abstractFree_rel _ _ hr hv.isUTerm]
    simp [hr,absTerms_arity x hv]
  · intro d k r v hr hv
    rw [abstractFree_nrel _ _ hr hv.isUTerm]
    simp [hr,absTerms_arity x hv]
  · intro d; simp [abstractFree,formulaConstruction]
  · intro d; simp [abstractFree,formulaConstruction]
  · intro d p q hp hq h₁ h₂
    have hc : IsSemiformula ℒₒᵣ (d+1) (abstractFree d x p ^⋏ abstractFree d x q) := by simp [h₁,h₂]
    simpa [abstractFree,formulaConstruction,hp.isUFormula,hq.isUFormula] using hc
  · intro d p q hp hq h₁ h₂
    have hc : IsSemiformula ℒₒᵣ (d+1) (abstractFree d x p ^⋎ abstractFree d x q) := by simp [h₁,h₂]
    simpa [abstractFree,formulaConstruction,hp.isUFormula,hq.isUFormula] using hc
  · intro d p hp h
    rw [abstractFree_all _ _ hp.isUFormula]
    simpa using h
  · intro d p hp h
    rw [abstractFree_ex _ _ hp.isUFormula]
    simpa using h

def bindAll (x p : V) : V := ^∀ (abstractFree 0 x p)

def terminalImp (x p w : V) : V := neg ℒₒᵣ (bindAll x p) ^⋎ w

theorem bindAll_formula {x p : V} (hp : IsFormula ℒₒᵣ p) :
    IsFormula ℒₒᵣ (bindAll x p) := by
  unfold bindAll
  simpa using abstractFree_arity x hp

theorem terminal_formula {x p w : V} (hp : IsFormula ℒₒᵣ p) (hw : IsFormula ℒₒᵣ w) :
    IsFormula ℒₒᵣ (terminalImp x p w) := by
  simp [terminalImp,bindAll_formula hp,hw]

end
end PropSnd.NumeralRule.NativeAbstraction
