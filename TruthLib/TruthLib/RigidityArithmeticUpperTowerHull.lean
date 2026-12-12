import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Finite
import TruthLib.RigidityArithmeticUpperTowerThinning

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 750000

/- A synchronized countable hull *before* taking the quotient.
As well as arithmetic Skolem functions it includes choices for both
truth values in witness searches, a local table code, forward images
and partial inverse images of all the adjacent end embeddings. -/
namespace Compact
open Filter

abbrev Panel := ℕ → Ladder
abbrev Row (P : Panel) (i : ℕ) := ∀ k : ℕ, ((P k).node i).carrier

noncomputable def up (P : Panel) (i : ℕ) (x : Row P i) : Row P (i+1) :=
  fun k => ((P k).edge i).map (x k)

noncomputable def down (P : Panel) (i : ℕ) (y : Row P (i+1)) : Row P i :=
  fun k => Classical.epsilon fun x => ((P k).edge i).map x = y k

inductive Op
  | zero | one | cutoff | add | mul | table | pos | neg
  | pick (n : ℕ) (φ : ArithmeticSemisentence (n+1))

def Op.idx : Op → (ℕ ⊕ Σ n, ArithmeticSemisentence (n+1))
  | .zero => .inl 0
  | .one => .inl 1
  | .cutoff => .inl 2
  | .add => .inl 3
  | .mul => .inl 4
  | .table => .inl 5
  | .pos => .inl 6
  | .neg => .inl 7
  | .pick n φ => .inr ⟨n,φ⟩

instance op_small : Countable Op := by
  have h : Function.Injective Op.idx := by
    intro x y e
    cases x <;> cases y <;> simp_all [Op.idx]
  exact h.countable

abbrev Op.arity : Op → ℕ
  | .zero | .one | .cutoff => 0
  | .table => 1
  | .add | .mul | .pos | .neg => 2
  | .pick n _ => n

noncomputable def act (A : Node) :
    (o : Op) → (Fin o.arity → A.carrier) → A.carrier
  | .zero, _ => 0
  | .one, _ => 1
  | .cutoff, _ => A.cut
  | .add, v => v 0 + v 1
  | .mul, v => v 0 * v 1
  | .table, v => Classical.choose (A.laws.coded (v 0))
  | .pos, v => Classical.epsilon (fun x => A.sat (v 0) (x ∷ v 1))
  | .neg, v => Classical.epsilon (fun x => ¬A.sat (v 0) (x ∷ v 1))
  | .pick _ φ, v => Classical.epsilon (fun x => A.carrier ⊧/(x :> v) φ)

noncomputable def run (P : Panel) (i : ℕ) (o : Op) (v : Fin o.arity → Row P i) :
    Row P i :=
  fun k => act ((P k).node i) o (fun j => v j k)

variable (P : Panel)

abbrev Family := ∀ i, Set (Row P i)

noncomputable def uprange (s : Family P) : (i : ℕ) → Set (Row P i)
  | 0 => ∅
  | i+1 => up P i '' s i

noncomputable def next (s : Family P) (i : ℕ) : Set (Row P i) :=
  s i ∪ uprange P s i ∪ (down P i '' s (i+1)) ∪
    ⋃ o : Op, Set.range (fun v : Fin o.arity → s i => run P i o (fun j => (v j).val))

noncomputable def level : ℕ → Family P
  | 0 => fun _ => ∅
  | n+1 => next P (level n)

noncomputable def hull (i : ℕ) : Set (Row P i) := ⋃ n, level P n i

theorem level_small (n : ℕ) : ∀ i, (level P n i).Countable := by
  induction n with
  | zero => exact fun _ => Set.countable_empty
  | succ n ih =>
    intro i
    have hu : (uprange P (level P n) i).Countable := by
      cases i with
      | zero => exact Set.countable_empty
      | succ i => exact (ih i).image _
    have : Countable (level P n i) := (ih i).to_subtype
    exact (((ih i).union hu).union ((ih (i+1)).image _)).union <|
      Set.countable_iUnion fun _ => Set.countable_range _

theorem hull_small (i : ℕ) : (hull P i).Countable :=
  Set.countable_iUnion fun n => level_small P n i

theorem level_le (i : ℕ) {n m : ℕ} (h : n ≤ m) :
    level P n i ⊆ level P m i := by
  induction m, h using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ m h ih => exact fun _ hx => Or.inl (Or.inl (Or.inl (ih hx)))

theorem hull_up (i : ℕ) {x : Row P i} (hx : x ∈ hull P i) :
    up P i x ∈ hull P (i+1) := by
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨n+1,Or.inl (Or.inl (Or.inr ⟨x,hn,rfl⟩))⟩

theorem hull_down (i : ℕ) {y : Row P (i+1)} (hy : y ∈ hull P (i+1)) :
    down P i y ∈ hull P i := by
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hy
  exact Set.mem_iUnion.mpr ⟨n+1,Or.inl (Or.inr ⟨y,hn,rfl⟩)⟩

theorem hull_run (i : ℕ) (o : Op) (v : Fin o.arity → Row P i)
    (hv : ∀ j, v j ∈ hull P i) : run P i o v ∈ hull P i := by
  choose n hn using fun j => Set.mem_iUnion.mp (hv j)
  obtain ⟨b,hb⟩ := Finite.bddAbove_range n
  have h (j) : v j ∈ level P b i := level_le P i (hb (Set.mem_range_self j)) (hn j)
  refine Set.mem_iUnion.mpr ⟨b+1,Or.inr (Set.mem_iUnion.mpr ⟨o,?_⟩)⟩
  exact ⟨fun j => ⟨v j,h j⟩,rfl⟩

end Compact

end TruthLib.RigidityArithmeticUpper.Tower
