import TruthLib.EAFieldLexerGraph
import TruthLib.EAFreeSlots
import TruthLib.EATypedSortGraph
import TruthLib.EATypedTermValueGraph

/-! Fixed ordinary-arithmetic formulas for the leaf and child graphs of
Paper III, on the actual raw-code lexer and term-evaluation registry.
The child functions are extracted as literal bit intervals. -/
namespace TruthLib.EAPaperLeafChildGraph
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EATypedPrefix TruthLib.EAFieldLexer TruthLib.EATypedTermValues

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

def treeGraph : ArithmeticSemisentence 3 :=
  “s i j. j ≤ i ∧ ∃ u, !endpointGraph u s i ∧ u ≤ j+1”

theorem treeGraph_spec (v : Fin 3 → V) :
    (V ⊧/v treeGraph) ↔ InTree (v 0) (v 1) (v 2) := by
  simp [treeGraph, endpointGraph_spec, InTree]

def binderAtGraph : ArithmeticSemisentence 3 :=
  “s k x. ∃ a, !tagGraph a s k ∧ (a = 9 ∨ a = 10) ∧ !nameGraph x s k”

theorem binderAtGraph_spec (v : Fin 3 → V) :
    (V ⊧/v binderAtGraph) ↔ BindsAt (v 0) (v 1) (v 2) := by
  simp [binderAtGraph, tagGraph_spec, nameGraph_spec, BindsAt, numeral_eq_natCast, eq_comm]

def openAtGraph : ArithmeticSemisentence 2 :=
  “s i. ∃ j ≤ i, ∃ x, !treeGraph s i j ∧ !tagGraph 1 s j ∧ !nameGraph x s j ∧
    (∀ k ≤ i, !treeGraph s i k → !treeGraph s k j → ¬ !binderAtGraph s k x)”

theorem openAtGraph_spec (v : Fin 2 → V) :
    (V ⊧/v openAtGraph) ↔ ∃ x, FreeSlot (v 0) (v 1) x := by
  simp [openAtGraph, treeGraph_spec, tagGraph_spec, nameGraph_spec, binderAtGraph_spec]
  change (∃ j ≤ v 1, InTree (v 0) (v 1) j ∧ 1 = tag (v 0) j ∧
    Uncaptured (v 0) (v 1) j (name (v 0) j)) ↔ _
  constructor
  · rintro ⟨j,hj,hT,ht,hu⟩
    exact ⟨name (v 0) j,j,hj,hT,ht.symm,rfl,hu⟩
  · rintro ⟨x,j,hj,hT,ht,hx,hu⟩
    exact ⟨j,hj,hT,ht.symm,hx.symm ▸ hu⟩

def closedRootGraph : ArithmeticSemisentence 4 :=
  “s t n i. !rawTokensGraph t s ∧ !lhDef n t ∧ i+1 = n ∧
    !sortGraph 2 t i ∧ !endpointGraph 1 t i ∧ ¬ !openAtGraph t i”

theorem closedRootGraph_spec (v : Fin 4 → V) :
    (V ⊧/v closedRootGraph) ↔
    v 1 = rawTokens (v 0) ∧ v 2 = EA.lh (v 1) ∧ v 3+1 = v 2 ∧
    sort (v 1) (v 3) = 2 ∧ endpoint (v 1) (v 3) = 1 ∧
    ¬∃ x, FreeSlot (v 1) (v 3) x := by
  simp [closedRootGraph, rawTokensGraph_spec, EA.lh_defined.iff, sortGraph_spec,
    endpointGraph_spec, openAtGraph_spec, eq_comm]

/-- The paper's E: a closed equality with sides of the same value. -/
def closedEqualityGraph : ArithmeticSemisentence 1 :=
  “s. ∃ t, ∃ n, ∃ i, ∃ l, ∃ r, ∃ a,
    !closedRootGraph s t n i ∧ !tagGraph 5 t i ∧
    !leftGraph l t i ∧ !rightGraph r t i ∧
    !typedValueGraph a t 0 l ∧ !typedValueGraph a t 0 r”

theorem closedEqualityGraph_spec (v : Fin 1 → V) :
    (V ⊧/v closedEqualityGraph) ↔
    ∃ i, let t := rawTokens (v 0)
         i+1 = EA.lh t ∧ sort t i = 2 ∧ endpoint t i = 1 ∧
         (¬∃ x, FreeSlot t i x) ∧ tag t i = 5 ∧
         value t 0 (left t i) = value t 0 (right t i) := by
  simp [closedEqualityGraph, closedRootGraph_spec, tagGraph_spec, leftGraph_spec,
    rightGraph_spec, typedValueGraph_spec, numeral_eq_natCast, and_assoc, eq_comm]

noncomputable def boundary (s n k : V) : V :=
  if k=0 then 0 else π₁ (znth (lexTable s (log s) n) (k-1))

def boundaryGraph : ArithmeticSemisentence 4 :=
  “z s n k. ∃ m, ∃ T, ∃ i, ∃ p, !logDef m s ∧ !lexTableGraph T s m n ∧
    !subDef i k 1 ∧ !znthDef p T i ∧ (k = 0 → z = 0) ∧ (k ≠ 0 → !pi₁Def z p)”

theorem boundaryGraph_spec (v : Fin 4 → V) :
    (V ⊧/v boundaryGraph) ↔ v 0 = boundary (v 1) (v 2) (v 3) := by
  by_cases h : v 3=0 <;> simp [boundaryGraph, boundary, h, log_defined.iff,
    lexTableGraph_spec, sub_defined.iff, EA.znth_defined.iff, pi₁_defined.iff]

/-- Literal coded interval: a new leading 1 followed by the contiguous
bits in the source corresponding to the endpoint registry for row i. -/
noncomputable def subtreeWord (s t n i : V) : V :=
  let a := boundary s n (n-(i+1))
  let b := boundary s n (n+1-endpoint t i)
  Exp.exp (b-a) + frontField s (log s) a (b-a)

def subtreeWordGraph : ArithmeticSemisentence 5 :=
  “z s t n i. ∃ u, ∃ j, ∃ k, ∃ a, ∃ b, ∃ w, ∃ m, ∃ p, ∃ h,
    !endpointGraph u t i ∧ !subDef j n (i+1) ∧ !subDef k (n+1) u ∧
    !boundaryGraph a s n j ∧ !boundaryGraph b s n k ∧ !subDef w b a ∧
    !logDef m s ∧ !frontFieldGraph p s m a w ∧ !expDef h w ∧ z = h+p”

theorem subtreeWordGraph_spec (v : Fin 5 → V) :
    (V ⊧/v subtreeWordGraph) ↔ v 0 = subtreeWord (v 1) (v 2) (v 3) (v 4) := by
  simp [subtreeWordGraph, subtreeWord, endpointGraph_spec, sub_defined.iff,
    boundaryGraph_spec, log_defined.iff, frontFieldGraph_spec, EA.exp_defined_deltaZero.iff]

/-- Negation and first-child extraction have the same bit operation but
distinct domains; binary tags are only the two Boolean connectives. -/
def negChildGraph : ArithmeticSemisentence 2 :=
  “s z. ∃ t, ∃ n, ∃ i, ∃ j, !closedRootGraph s t n i ∧
    !tagGraph 6 t i ∧ !leftGraph j t i ∧ !subtreeWordGraph z s t n j”

def binaryLeftGraph : ArithmeticSemisentence 2 :=
  “s z. ∃ t, ∃ n, ∃ i, ∃ j, ∃ a, !closedRootGraph s t n i ∧
    !tagGraph a t i ∧ (a = 7 ∨ a = 8) ∧ !leftGraph j t i ∧ !subtreeWordGraph z s t n j”

def binaryRightGraph : ArithmeticSemisentence 2 :=
  “s z. ∃ t, ∃ n, ∃ i, ∃ j, ∃ a, !closedRootGraph s t n i ∧
    !tagGraph a t i ∧ (a = 7 ∨ a = 8) ∧ !rightGraph j t i ∧ !subtreeWordGraph z s t n j”

def ClosedRoot (s i : V) : Prop :=
  let t := rawTokens s
  i+1 = EA.lh t ∧ sort t i = 2 ∧ endpoint t i = 1 ∧ ¬∃ x, FreeSlot t i x

theorem negChildGraph_spec (v : Fin 2 → V) :
    (V ⊧/v negChildGraph) ↔
    ∃ i, let t := rawTokens (v 0)
         ClosedRoot (v 0) i ∧ tag t i = 6 ∧
         v 1 = subtreeWord (v 0) t (EA.lh t) (left t i) := by
  simp [negChildGraph, ClosedRoot, closedRootGraph_spec, tagGraph_spec, leftGraph_spec,
    subtreeWordGraph_spec, numeral_eq_natCast, and_assoc, eq_comm]

theorem binaryLeftGraph_spec (v : Fin 2 → V) :
    (V ⊧/v binaryLeftGraph) ↔
    ∃ i, let t := rawTokens (v 0)
         ClosedRoot (v 0) i ∧ (tag t i = 7 ∨ tag t i = 8) ∧
         v 1 = subtreeWord (v 0) t (EA.lh t) (left t i) := by
  simp [binaryLeftGraph, ClosedRoot, closedRootGraph_spec, tagGraph_spec, leftGraph_spec,
    subtreeWordGraph_spec, numeral_eq_natCast, and_assoc, eq_comm]

theorem binaryRightGraph_spec (v : Fin 2 → V) :
    (V ⊧/v binaryRightGraph) ↔
    ∃ i, let t := rawTokens (v 0)
         ClosedRoot (v 0) i ∧ (tag t i = 7 ∨ tag t i = 8) ∧
         v 1 = subtreeWord (v 0) t (EA.lh t) (right t i) := by
  simp [binaryRightGraph, ClosedRoot, closedRootGraph_spec, tagGraph_spec, rightGraph_spec,
    subtreeWordGraph_spec, numeral_eq_natCast, and_assoc, eq_comm]

end TruthLib.EAPaperLeafChildGraph
