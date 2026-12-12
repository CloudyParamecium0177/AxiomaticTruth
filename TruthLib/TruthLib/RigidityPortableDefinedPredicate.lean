import TruthLib.Arithmetic.DefinedPredicate

namespace TruthLib.RigidityPortableBounded
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open ATPortableBounded
open scoped FFL.FirstOrder.Arithmetic

variable {K : Language} [K.ORing]

def predTerm (K : Language) [K.ORing] : Term n → Semiterm K ℕ n :=
  TruthLib.Arithmetic.DefinedPredicate.predTerm K

def predForm (τ : Semiformula K ℕ 1) : PredFormula n → Semiformula K ℕ n :=
  TruthLib.Arithmetic.DefinedPredicate.predForm τ

variable {M : Type} [ORingStructure M] [Tarski.Structure K M] [Tarski.Structure.ORing K M]

theorem predTerm_val (t : Term n) (e : Fin n → M) (a : ℕ → M) :
    (predTerm K t).val e a = t.val e :=
  TruthLib.Arithmetic.DefinedPredicate.predTerm_val (K := K) t e a

theorem predForm_holds (τ : Semiformula K ℕ 1) (p : PredFormula n)
    (e : Fin n → M) (a : ℕ → M) :
    (predForm τ p).Eval e a ↔ p.holds (fun x => τ.Eval ![x] a) e :=
  TruthLib.Arithmetic.DefinedPredicate.predForm_holds τ p e a

/-- A predicate actually defined in a modern inductive expansion satisfies
the portable raw predicate-induction scheme. Parameters of its defining
formula and the induction formula are kept in disjoint free slots. -/
theorem modern_induction_of_definition
    (hI : M↓[K] ⊧* InductionScheme K (fun _ => True))
    (τ : Semiformula K ℕ 1) (a : ℕ → M) :
    PredBoundedInduction (fun x => τ.Eval ![x] a) :=
  TruthLib.Arithmetic.DefinedPredicate.modern_induction_of_definition hI τ a

#print axioms predForm_holds
#print axioms modern_induction_of_definition
end TruthLib.RigidityPortableBounded
