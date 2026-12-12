import Foundation.FirstOrder.Arithmetic.Schemata
import TruthLib.PortablePredBoundedInduction

/-! Evaluate the portable bounded grammar in an arithmetical expansion.
The defining formula may use parameters, kept apart from induction parameters. -/

namespace TruthLib.Arithmetic.DefinedPredicate
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open ATPortableBounded
open scoped FFL.FirstOrder.Arithmetic

variable {K : Language} [K.ORing]

def predTerm (K : Language) [K.ORing] : Term n → Semiterm K ℕ n
  | .var i => #i
  | .zero => ‘0’
  | .one => ‘1’
  | .add t u => ‘!!(predTerm K t) + !!(predTerm K u)’
  | .mul t u => ‘!!(predTerm K t) * !!(predTerm K u)’

def predForm (τ : Semiformula K ℕ 1) : PredFormula n → Semiformula K ℕ n
  | .eq t u => Semiformula.Operator.Eq.eq.operator ![predTerm K t,predTerm K u]
  | .less t u => Semiformula.Operator.LT.lt.operator ![predTerm K t,predTerm K u]
  | .pred t => τ ⇜ ![predTerm K t]
  | .neg p => ∼predForm τ p
  | .conj p q => predForm τ p ⋏ predForm τ q
  | .exLt t p => (predForm τ p).bexsLT (predTerm K t)

variable {M : Type} [ORingStructure M] [Tarski.Structure K M] [Tarski.Structure.ORing K M]

theorem predTerm_val (t : Term n) (e : Fin n → M) (a : ℕ → M) :
    (predTerm K t).val e a = t.val e := by
  induction t <;> simp [predTerm, Term.val, *]

theorem predForm_holds (τ : Semiformula K ℕ 1) (p : PredFormula n)
    (e : Fin n → M) (a : ℕ → M) :
    (predForm τ p).Eval e a ↔ p.holds (fun x => τ.Eval ![x] a) e := by
  induction p with
  | eq t u => simp [predForm,PredFormula.holds,predTerm_val]
  | less t u => simp [predForm,PredFormula.holds,predTerm_val]
  | pred t =>
    have he : ((predTerm K t).val e a : M) = t.val e := predTerm_val t e a
    simp [predForm,PredFormula.holds,he,Function.comp_def,Matrix.constant_eq_singleton]
  | neg p ih => simp [predForm,PredFormula.holds,ih]
  | conj p q hp hq => simp [predForm,PredFormula.holds,hp,hq]
  | exLt t p ih =>
    have he (x : M) : Fin.cases x e = x :> e := by
      funext i
      cases i using Fin.cases <;> rfl
    simp [predForm,PredFormula.holds,predTerm_val,ih,he]


/-- A predicate actually defined in a modern inductive expansion satisfies
the portable raw predicate-induction scheme. Parameters of its defining
formula and the induction formula are kept in disjoint free slots. -/
theorem modern_induction_of_definition
    (hI : M↓[K] ⊧* InductionScheme K (fun _ => True))
    (τ : Semiformula K ℕ 1) (a : ℕ → M) :
    PredBoundedInduction (fun x => τ.Eval ![x] a) := by
  intro k p e h0 hs x
  let τ' : Semiformula K ℕ 1 := Rew.rewriteMap (fun j : ℕ => k+j) ▹ τ
  let f : Semiformula K ℕ (k+1) := predForm τ' p
  let r : Semiformula K ℕ 1 := f ⇜ (#0 :> (fun i : Fin k => Semiterm.fvar i.val))
  let v : ℕ → M := fun j => if hj : j<k then e ⟨j,hj⟩ else a (j-k)
  have vleft (i : Fin k) : v i.val = e i := by simp [v]
  have vright (j : ℕ) : v (k+j) = a j := by
    have hj : ¬ k+j<k := by omega
    simp [v,hj]
  have eq (y : M) : r.Eval ![y] v ↔ p.holds (fun z => τ.Eval ![z] a) (Fin.cases y e) := by
    have he : ((Semiterm.val (L:=K) ![y] v) ∘ (#0 :> (fun i : Fin k => Semiterm.fvar i.val))) =
        Fin.cases y e := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact vleft i
    have hp : (fun z : M => τ'.Eval ![z] v) = (fun z : M => τ.Eval ![z] a) := by
      funext z
      simp [τ',Semiformula.eval_rewriteMap,vright]
    dsimp only [r]
    rw [Semiformula.eval_substs,he]
    dsimp only [f]
    rw [predForm_holds,hp]
  have hm : M↓[K] ⊧ .univCl (succInd r) :=
    (models_theory_iff.mp hI) _ ⟨r,trivial,rfl⟩
  have hsem : ∀ a : ℕ → M, r.Eval ![0] a →
      (∀ y : M, r.Eval ![y] a → r.Eval ![y+1] a) → ∀ y, r.Eval ![y] a := by
    simpa [models_iff,Semiformula.eval_univCl,succInd,Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using hm
  exact (eq x).mp (hsem v ((eq 0).mpr h0) (fun y hy => (eq (y+1)).mpr (hs y ((eq y).mp hy))) x)

end TruthLib.Arithmetic.DefinedPredicate
