import PropSnd.NumeralRule.NativeAbstraction
import PropSnd.NumeralRule.NamedTermEncodeArity
import Foundation.FirstOrder.Bootstrapping.Syntax.Formula.Functions

/-! PA-internal translation of old named formula codes to native NNF codes.
The table stores both polarities, so old negation is an actual swap of rows.
The recursion is on the internal old numeric code, not on a Lean syntax tree. -/
namespace PropSnd.NumeralRule.NamedEncode
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic NativeAbstraction
open scoped LO.FirstOrder.Arithmetic
set_option maxHeartbeats 1500000
noncomputable section
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def row (p h : V) : V :=
  let s := p / 4
  let e := p % 4
  let l := π₁ s
  let r := π₂ s
  let a := nth h l
  let b := nth h r
  if e=0 then ⟪qqEQ (encodeTerm l) (encodeTerm r), qqNEQ (encodeTerm l) (encodeTerm r)⟫
  else if e=1 then ⟪π₂ (nth h s), π₁ (nth h s)⟫
  else if e=2 then ⟪qqAnd (π₁ a) (π₁ b), qqOr (π₂ a) (π₂ b)⟫
  else ⟪qqAll (abstractFree 0 l (π₁ b)), qqEx (abstractFree 0 l (π₂ b))⟫

def rowGraph : 𝚺₁.Semisentence 3 :=
  .mkSigma “y p h. ∃ s e l r a b, !divDef s p 4 ∧ !remDef e p 4 ∧
    !pairDef s l r ∧ !nthDef a h l ∧ !nthDef b h r ∧
    ((e = 0 ∧ ∃ t u ac bc, !encodeTermProgram.graph t l ∧ !encodeTermProgram.graph u r ∧
      !qqEQDef ac t u ∧ !qqNEQDef bc t u ∧ !pairDef y ac bc) ∨
     (e = 1 ∧ ∃ w c d, !nthDef w h s ∧ !pairDef w c d ∧ !pairDef y d c) ∨
     (e = 2 ∧ ∃ a0 a1 b0 b1 c d, !pairDef a a0 a1 ∧ !pairDef b b0 b1 ∧
       !qqAndDef c a0 b0 ∧ !qqOrDef d a1 b1 ∧ !pairDef y c d) ∨
     (e ≠ 0 ∧ e ≠ 1 ∧ e ≠ 2 ∧ ∃ b0 b1 a0 a1 c d, !pairDef b b0 b1 ∧
       !abstractFreeGraph a0 0 l b0 ∧ !abstractFreeGraph a1 0 l b1 ∧
       !qqAllDef c a0 ∧ !qqExDef d a1 ∧ !pairDef y c d))”

private theorem exists_pair_iff (n : V) (P : V → V → Prop) :
    (∃ a b, n=⟪a,b⟫ ∧ P a b) ↔ P (π₁ n) (π₂ n) := by
  constructor
  · rintro ⟨a,b,rfl,h⟩; simpa using h
  · intro h; exact ⟨_,_,(pair_unpair n).symm,h⟩

private instance termVia : 𝚺₁-Function₁ (encodeTerm : V → V) via encodeTermProgram.graph :=
  (encodeTermProgram.impl (V:=V)).spec

instance row_defined : 𝚺₁-Function₂ (row : V → V → V) via rowGraph := .mk fun v => by
  by_cases h0 : v 1 % 4 = 0 <;> by_cases h1 : v 1 % 4 = 1 <;> by_cases h2 : v 1 % 4 = 2 <;>
    simp [rowGraph,row,exists_pair_iff,abstractFree_defined.iff,termVia.iff,h0,h1,h2] at *

def tableBlueprint : PR.Blueprint 0 where
  zero := .mkSigma “y. y = 0”
  succ := .mkSigma “y h p. ∃ x, !rowGraph x p h ∧ !concatDef y h x”

def construction : PR.Construction V tableBlueprint where
  zero _ := 0
  succ _ p h := concat h (row p h)
  zero_defined := .mk fun v => by simp [tableBlueprint]
  succ_defined := .mk fun v => by simp [tableBlueprint,row_defined.iff]

def table (p : V) : V := construction.result ![] p
def formulaPair (p : V) : V := row p (table p)
def encodeFormula (p : V) : V := π₁ (formulaPair p)
def encodeComplement (p : V) : V := π₂ (formulaPair p)

theorem table_zero : table (0:V) = 0 := by simp [table,construction]
theorem table_succ (p : V) : table (p+1) = concat (table p) (formulaPair p) := by
  simp [table,construction,formulaPair]
def tableGraph : 𝚺₁.Semisentence 2 := tableBlueprint.resultDef
instance table_defined : 𝚺₁-Function₁ (table : V → V) via tableGraph := .mk fun v => by
  simp [tableGraph,table,construction.result_defined_iff,Matrix.empty_eq]

instance table_definable : 𝚺₁-Function₁ (table : V → V) := table_defined.to_definable
instance row_definable : 𝚺₁-Function₂ (row : V → V → V) := row_defined.to_definable

theorem table_len (p : V) : len (table p) = p := by
  induction p using paInd
  · arith_def
  case z => simp [table_zero]
  case step p ih => simp [table_succ,ih]

theorem table_nth {i p : V} (hi : i < p) : nth (table p) i = formulaPair i := by
  suffices h : ∀ p : V, ∀ i < p, nth (table p) i = formulaPair i from h p i hi
  apply paInd
  · unfold formulaPair
    arith_def
  · intro j hj; exact (not_lt_of_ge (zero_le j) hj).elim
  · intro b ih j hj
    rw [table_succ]
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with h | rfl
    · exact (concat_nth_lt _ _ (by simpa [table_len] using h)).trans (ih _ h)
    · rw [concat_nth_len' _ _ (table_len _)]

end
end PropSnd.NumeralRule.NamedEncode
