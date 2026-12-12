import PropSnd.NumeralRule.PositiveHistoryDepth
import PropSnd.Witness.Assignment

/-! Exact arithmetic graph fragments of the local C_c generator. The
assignment is the canonical internal vector of values at the free
variable list, not a standard tuple of restricted length. -/
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def fvP (f : Program) : Program := .call fvlProg (.pair f f)

@[simp] theorem fvP_read (f : Program) (q : V) : (fvP f).eval q = fvl (f.eval q) := by
  simp [fvP,fvl,fvlUpTo]

def zipP (x a : Program) : Program := .table zipStep (.length x) (.pair x a)
def restrictP (e x : Program) : Program := .table restrStep (.length x) (.pair e x)

@[simp] theorem zipP_read (x a : Program) (q : V) :
    (zipP x a).eval q = zipEnv (x.eval q) (a.eval q) := by
  simp [zipP,zipEnv,table_eval]

@[simp] theorem restrictP_read (e x : Program) (q : V) :
    (restrictP e x).eval q = Witness.restr (e.eval q) (x.eval q) := by
  simp [restrictP,Witness.restr,table_eval]

def parentEnvP (f a : Program) : Program := zipP (fvP f) a

def childAssignP (f a g : Program) : Program :=
  restrictP (parentEnvP f a) (fvP g)

def boundAssignP (f a x v g : Program) : Program :=
  restrictP (.snoc (parentEnvP f a) (.pair x v)) (fvP g)

def legalP (f a : Program) : Program := .testEq (.length a) (.length (fvP f))

def depthGuardP : Program :=
  let f := Program.fst .arg
  let a := Program.fst (.snd .arg)
  let d := Program.snd (.snd .arg)
  .testAnd (legalP f a) (.testEq (.minus (.call depthP f) d) .zero)

def depthGuardDef : Semisentence ℒₒᵣ 3 :=
  “f a d. ∃ p q, !pairDef p a d ∧ !pairDef q f p ∧ !depthGuardP.graph 1 q”

theorem depthGuard_read (f a d : V) :
    Semiformula.Evalbm V ![f,a,d] depthGuardDef ↔ Legal f a ∧ logicalDepth f ≤ d := by
  have h : Semiformula.Evalbm V ![f,a,d] depthGuardDef ↔ depthGuardP.eval ⟪f,⟪a,d⟫⟫ = 1 := by
    simp [depthGuardDef,(Program.impl (V:=V) depthGuardP).spec.iff,eq_comm]
  rw [h]
  simp [depthGuardP,legalP,Legal,logicalDepth]

def childAssignCodeP : Program := childAssignP (.fst .arg) (.fst (.snd .arg)) (.snd (.snd .arg))

def childAssignDef : Semisentence ℒₒᵣ 4 :=
  “f a g b. ∃ x y, !pairDef x a g ∧ !pairDef y f x ∧ !childAssignCodeP.graph b y”

theorem childAssign_read (f a g b : V) :
    Semiformula.Evalbm V ![f,a,g,b] childAssignDef ↔
      b = Witness.restr (zipEnv (fvl f) a) (fvl g) := by
  have h : Semiformula.Evalbm V ![f,a,g,b] childAssignDef ↔ b = childAssignCodeP.eval ⟪f,⟪a,g⟫⟫ := by
    simp [childAssignDef,(Program.impl (V:=V) childAssignCodeP).spec.iff]
  rw [h]
  simp [childAssignCodeP,childAssignP,parentEnvP]

def boundAssignCodeP : Program :=
  let f := Program.fst .arg
  let a := Program.fst (.snd .arg)
  let x := Program.fst (.snd (.snd .arg))
  let v := Program.fst (.snd (.snd (.snd .arg)))
  let g := Program.snd (.snd (.snd (.snd .arg)))
  boundAssignP f a x v g

def boundAssignDef : Semisentence ℒₒᵣ 6 :=
  “f a x v g b. ∃ p₁ p₂ p₃ p₄, !pairDef p₁ v g ∧ !pairDef p₂ x p₁ ∧ !pairDef p₃ a p₂ ∧
    !pairDef p₄ f p₃ ∧ !boundAssignCodeP.graph b p₄”

theorem boundAssign_read (f a x v g b : V) :
    Semiformula.Evalbm V ![f,a,x,v,g,b] boundAssignDef ↔
      b = Witness.restr (concat (zipEnv (fvl f) a) ⟪x,v⟫) (fvl g) := by
  have h : Semiformula.Evalbm V ![f,a,x,v,g,b] boundAssignDef ↔ b = boundAssignCodeP.eval ⟪f,⟪a,⟪x,⟪v,g⟫⟫⟫⟫ := by
    simp [boundAssignDef,(Program.impl (V:=V) boundAssignCodeP).spec.iff]
  rw [h]
  simp [boundAssignCodeP,boundAssignP,parentEnvP]

def eqAtP : Program :=
  let f := Program.fst .arg
  let a := Program.snd .arg
  let g := Program.quot f (.constant 4)
  let e := parentEnvP f a
  .testAnd (.testEq (.modulo f (.constant 4)) .zero)
    (.testEq (.call tvalProg (.pair e (.fst g))) (.call tvalProg (.pair e (.snd g))))

def eqAtDef : Semisentence ℒₒᵣ 2 :=
  “f a. ∃ p, !pairDef p f a ∧ !eqAtP.graph 1 p”

theorem eqAt_read (f a : V) :
    Semiformula.Evalbm V ![f,a] eqAtDef ↔
      f % 4 = 0 ∧ tvalE (zipEnv (fvl f) a) (π₁ (f/4)) = tvalE (zipEnv (fvl f) a) (π₂ (f/4)) := by
  have h : Semiformula.Evalbm V ![f,a] eqAtDef ↔ eqAtP.eval ⟪f,a⟫ = 1 := by
    simp [eqAtDef,(Program.impl (V:=V) eqAtP).spec.iff,eq_comm]
  rw [h]
  simp [eqAtP,parentEnvP,tvalE]

theorem eqAt_eqn (x y a : V) :
    Semiformula.Evalbm V ![eqn x y,a] eqAtDef ↔
      tvalE (zipEnv (fvl (eqn x y)) a) x = tvalE (zipEnv (fvl (eqn x y)) a) y := by
  rw [eqAt_read]
  simp [eqn]

def negShapeDef : Semisentence ℒₒᵣ 2 := “f g. f = g*4+1”
def andShapeDef : Semisentence ℒₒᵣ 3 :=
  “f g h. ∃ v, !pairDef v g h ∧ f = v*4+2”
def allShapeDef : Semisentence ℒₒᵣ 3 :=
  “f x g. ∃ v, !pairDef v x g ∧ f = v*4+3”

theorem negShape_read (f g : V) :
    Semiformula.Evalbm V ![f,g] negShapeDef ↔ f = Code.neg g := by
  simp [negShapeDef,Code.neg]

theorem andShape_read (f g h : V) :
    Semiformula.Evalbm V ![f,g,h] andShapeDef ↔ f = Code.and g h := by
  simp [andShapeDef,Code.and]

theorem allShape_read (f x g : V) :
    Semiformula.Evalbm V ![f,x,g] allShapeDef ↔ f = Code.allQ x g := by
  simp [allShapeDef,Code.allQ]

end PropSnd.NumeralRule.PositiveHistory
