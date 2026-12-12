import TruthLib.PortableArithmetic
import TruthLib.RigidityArithmeticUpperTowerTraceReading

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 750000

namespace Trace
open ATPortableBounded
open ATPortableBounded.GroundTrace (bv bin atom prop ValueRow TermRow FormulaRow Computes)
set_option maxHeartbeats 1350000
set_option maxRecDepth 2600
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open ATPortableBounded.GroundTrace (RawPA PureTerm PureFormula)

/-- Interpret the external arithmetic induction grammar. The
parameter variables are separate from bound de Bruijn slots. -/
def pureTerm : PureTerm n → FirstOrder.Semiterm ℒₒᵣ ℕ n
  | .bvar i => #i
  | .fvar j => .fvar j
  | .zero => ‘0’
  | .one => ‘1’
  | .add a b => ‘!!(pureTerm a) + !!(pureTerm b)’
  | .mul a b => ‘!!(pureTerm a) * !!(pureTerm b)’

def pureFormula : PureFormula n → FirstOrder.Semiformula ℒₒᵣ ℕ n
  | .verum => ⊤
  | .falsum => ⊥
  | .eq a b => FirstOrder.Semiformula.Operator.Eq.eq.operator ![pureTerm a,pureTerm b]
  | .less a b => FirstOrder.Semiformula.Operator.LT.lt.operator ![pureTerm a,pureTerm b]
  | .neg p => ∼pureFormula p
  | .conj p q => pureFormula p ⋏ pureFormula q
  | .disj p q => pureFormula p ⋎ pureFormula q
  | .all p => ∀¹ pureFormula p
  | .exs p => ∃¹ pureFormula p

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem pureTerm_val (t : PureTerm n) (e : Fin n → M) (v : ℕ → M) :
    (pureTerm t).val e v = t.val e v := by
  induction t <;> simp [pureTerm,PureTerm.val, *]

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem pureFormula_holds (p : PureFormula n) (e : Fin n → M) (v : ℕ → M) :
    (pureFormula p).Eval e v ↔ p.holds e v := by
  have ext {k : ℕ} (a : Fin k → M) (x : M) : Fin.cases x a = x :> a := by
    funext i
    cases i using Fin.cases <;> rfl
  induction p <;> simp [pureFormula,PureFormula.holds,pureTerm_val, *]

theorem induction_scheme (p : PureFormula 1) (v : ℕ → M) :
    p.holds (fun _ => 0) v →
    (∀ x, p.holds (fun _ => x) v → p.holds (fun _ => x+1) v) →
    ∀ x, p.holds (fun _ => x) v := by
  have hm : M↓[ℒₒᵣ] ⊧ .univCl (succInd (pureFormula p)) :=
    (models_theory_iff.mp (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔)) _
      (Or.inr ⟨pureFormula p,trivial,rfl⟩)
  have hs : ∀ a : ℕ → M, (pureFormula p).Eval ![0] a →
      (∀ y : M, (pureFormula p).Eval ![y] a → (pureFormula p).Eval ![y+1] a) →
      ∀ y, (pureFormula p).Eval ![y] a := by
    simpa [models_iff,FirstOrder.Semiformula.eval_univCl,succInd,
      FirstOrder.Semiformula.eval_substs,Matrix.constant_eq_singleton] using hm
  simpa only [pureFormula_holds,Matrix.constant_eq_singleton] using hs v

theorem raw_pa (A : Type) [ORingStructure A] [A↓[ℒₒᵣ] ⊧* 𝗣𝗔] : RawPA A where
  castZero := by simp
  castSucc := fun _ => by simp
  addZero := fun _ => by simp
  addAssoc := add_assoc
  addComm := add_comm
  addEqOfLt := Arithmetic.add_eq_of_lt
  zeroLe := fun x => not_lt.mpr (Arithmetic.zero_le x)
  zeroLtOne := Arithmetic.zero_lt_one
  oneLeOfZeroLt := fun x hx => not_lt.mpr (Arithmetic.one_le_of_zero_lt x hx)
  addLtAdd := Arithmetic.add_lt_add
  mulZero := fun _ => by simp
  mulOne := fun _ => by simp
  mulAssoc := mul_assoc
  mulComm := mul_comm
  mulLtMul := fun x y z h => Arithmetic.mul_lt_mul x y z h.1 h.2
  distr := Arithmetic.mul_add_distr
  ltIrrefl := Arithmetic.lt_irrefl
  ltTrans := fun _ _ _ h => h.1.trans h.2
  ltTri := Arithmetic.lt_tri
  induction := induction_scheme

/-- This closed proposition uses only the shared arithmetic operations,
the induction syntax, the raw trace reader, and the fixed chosen marker.
There is no Foundation-specific model predicate in the conclusion. -/
theorem source : GroundTrace.Source := by
  obtain ⟨A,_,_,_,S,b,h⟩ := countable_reading
  exact ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,S,b,raw_pa A,h⟩
end Trace

end TruthLib.RigidityArithmeticUpper.Tower
