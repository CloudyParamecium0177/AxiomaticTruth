import PropSnd.Derivation
import PropSnd.Transport
import PropSnd.Syntax

/-!
# Closed propositional derivations for the successor-shift selector

The atoms `Z j` and the payloads can be arbitrary formulas.  In particular
the proof does not need them to be different.  The numerical path iterator
acts on derivation trees and inserts an implication elimination at every
edge.  The output is built from natural-deduction constructors.
-/

namespace PropSnd.ShiftProof

universe u

variable {α : Type u}

def guard (Z : Nat → Form α) (H a i : Nat) : Form α :=
  allOf (fun s => (Z (s + a)).iff (Z (s + i))) (List.range H)

def endpoints (Z : Nat → Form α) (b : Nat) : Form α :=
  (Z b).conj (Z (b + Shift.period b)).neg

def windowSize (b : Nat) : Nat := b + Shift.period b + 1

def rows (Z payload : Nat → Form α) (b a : Nat) : List (Form α × Form α) :=
  (List.range b).map fun i => (guard Z (windowSize b) a i, payload i)

/-- In the diagonal guard each displayed equivalence is reflexive. -/
def diagonal (Z : Nat → Form α) (H a : Nat) (Γ : List (Form α)) :
    ND Γ (guard Z H a a) :=
  allOfIntro (fun s => (Z (s + a)).iff (Z (s + a))) (List.range H) (fun _ => ND.iffRefl)

/-- Read the indicated biconditional from the complete guard. -/
def readEdge (Z : Nat → Form α) {H a i s : Nat} (hs : s < H)
    {Γ : List (Form α)} (g : ND Γ (guard Z H a i)) :
    ND Γ ((Z (s + a)).iff (Z (s + i))) := by
  let j : Fin (List.range H).length := ⟨s, by simpa using hs⟩
  simpa [j, List.get_eq_getElem] using
    allOfGet (fun k => (Z (k + a)).iff (Z (k + i))) (List.range H) j g

/-- With the two endpoint literals as hypothesis, a wrong row is refutable. -/
def wrongRow (Z : Nat → Form α) {b a i : Nat}
    (ha : a < b) (hi : i < b) (ne : a ≠ i) :
    ND [endpoints Z b] (guard Z (windowSize b) a i).neg := by
  apply ND.impI
  let G := guard Z (windowSize b) a i
  let E := endpoints Z b
  let Γ := [G, E]
  have g : ND Γ G := ND.hyp (by simp [Γ])
  have e : ND Γ E := ND.hyp (by simp [Γ])
  let both (s : Nat) (hs : s < windowSize b) :
      (ND Γ (Z (s+a)) → ND Γ (Z (s+i))) ×
      (ND Γ (Z (s+i)) → ND Γ (Z (s+a))) :=
    let edge := readEdge Z (H := windowSize b) (a := a) (i := i) (s := s) hs g
    (fun d => ND.impE (ND.conjL edge) d, fun d => ND.impE (ND.conjR edge) d)
  have last : ND Γ (Z (b + Shift.period b)) :=
    Shift.iterateWindow (A := fun j => ND Γ (Z j)) ha hi ne both (ND.conjL e)
  exact ND.impE (ND.conjR e) last

/-- An actual closed proof of the row selection implication (equation 4). -/
def closedProof (Z payload : Nat → Form α) {b a : Nat} (ha : a < b) :
    ND [] ((endpoints Z b).imp ((matrix (rows Z payload b a)).iff (payload a))) := by
  let j : Fin (rows Z payload b a).length := ⟨a, by simpa [rows] using ha⟩
  have good : ND [] (((rows Z payload b a).get j).1) := by
    simpa [rows, j, List.get_eq_getElem] using diagonal Z (windowSize b) a []
  have bad (k : Fin (rows Z payload b a).length) (hk : k ≠ j) :
      ND [endpoints Z b] (((rows Z payload b a).get k).1).neg := by
    have hi : k.val < b := by simpa [rows] using k.isLt
    have ne : a ≠ k.val := fun h => hk (Fin.ext h.symm)
    simpa [rows, List.get_eq_getElem] using wrongRow Z ha hi ne
  simpa [j, rows, List.get_eq_getElem] using
    matrixProof (endpoints Z b) (rows Z payload b a) j good bad

/-- Propositional parsing of arithmetic syntax. A quantifier and its entire
    body form one propositional atom. Equalities retain both term trees. -/
def skeleton : Syntax.Formula → Form Syntax.Formula
  | .eqn l r => .atom (.eqn l r)
  | .bot => .bot
  | .conj f g => .conj (skeleton f) (skeleton g)
  | .disj f g => .disj (skeleton f) (skeleton g)
  | .imp f g => .imp (skeleton f) (skeleton g)
  | .exst v f => .atom (.exst v f)

private theorem skeletonFold
    (op : Syntax.Formula → Syntax.Formula → Syntax.Formula)
    (op' : Form Syntax.Formula → Form Syntax.Formula → Form Syntax.Formula)
    (hop : ∀ f g, skeleton (op f g) = op' (skeleton f) (skeleton g))
    (fs : List Syntax.Formula) (initial : Syntax.Formula) :
    skeleton (fs.foldl op initial) = (fs.map skeleton).foldl op' (skeleton initial) := by
  induction fs generalizing initial with
  | nil => rfl
  | cons f fs ih =>
    change skeleton (fs.foldl op (op initial f)) =
      (fs.map skeleton).foldl op' (op' (skeleton initial) (skeleton f))
    rw [ih, hop]

private theorem skeletonAnd {ι : Type} (f : ι → Syntax.Formula) (xs : List ι) :
    skeleton (Syntax.andList (xs.map f)) = allOf (fun i => skeleton (f i)) xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    change skeleton ((xs.map f).foldl Syntax.Formula.conj (f x)) =
      (xs.map (fun i => skeleton (f i))).foldl Form.conj (skeleton (f x))
    simpa only [List.map_map, Function.comp_def] using
      skeletonFold Syntax.Formula.conj Form.conj (fun _ _ => rfl) (xs.map f) (f x)

private theorem skeletonOr {ι : Type} (f : ι → Syntax.Formula) (xs : List ι) :
    skeleton (Syntax.orList (xs.map f)) = anyOf (fun i => skeleton (f i)) xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    change skeleton ((xs.map f).foldl Syntax.Formula.disj (f x)) =
      (xs.map (fun i => skeleton (f i))).foldl Form.disj (skeleton (f x))
    simpa only [List.map_map, Function.comp_def] using
      skeletonFold Syntax.Formula.disj Form.disj (fun _ _ => rfl) (xs.map f) (f x)

private theorem anyOf_map {ι κ : Type} (f : κ → Form α) (g : ι → κ) (xs : List ι) :
    anyOf f (xs.map g) = anyOf (fun i => f (g i)) xs := by
  cases xs with
  | nil => rfl
  | cons x xs => simp only [List.map_cons, anyOf, List.map_map, Function.comp_def]

theorem skeletonGuard (p H a i : Nat) :
    skeleton (Syntax.closedGuard p H a i) =
      guard (fun j => skeleton (Syntax.Z p j)) H a i := by
  unfold Syntax.closedGuard guard
  rw [skeletonAnd] <;> rfl

theorem skeletonMatrix (b a : Nat) (payload : Nat → Syntax.Formula) :
    skeleton (Syntax.closedMatrix b (windowSize b) b a payload) =
      matrix (rows (fun j => skeleton (Syntax.Z b j)) (fun j => skeleton (payload j)) b a) := by
  unfold Syntax.closedMatrix matrix rows
  rw [skeletonOr, anyOf_map]
  simp only [skeleton, skeletonGuard, rowForm]

/-- Equation (4) in the concrete arithmetic syntax of the selector. In
    particular its selected matrix is the literal result of substituting a
    numeral into the open arithmetic formula. -/
def instanceFormula (payload : Nat → Syntax.Formula) (x b a : Nat) : Syntax.Formula :=
  .imp (.conj (Syntax.Z b b) (.imp (Syntax.Z b (b + Shift.period b)) .bot))
    (.iff (Syntax.subst x a (Syntax.matrix b (windowSize b) b x payload)) (payload a))

def numeralInstanceProof (payload : Nat → Syntax.Formula) (x : Nat) {b a : Nat}
    (ha : a < b) (hclosed : ∀ i, Syntax.Closed (payload i)) :
    ND [] (skeleton (instanceFormula payload x b a)) := by
  change ND [] ((endpoints (fun j => skeleton (Syntax.Z b j)) b).imp
    ((skeleton (Syntax.subst x a (Syntax.matrix b (windowSize b) b x payload))).iff
      (skeleton (payload a))))
  rw [Syntax.subst_matrix b (windowSize b) b x a payload hclosed, skeletonMatrix]
  exact closedProof _ _ ha

end PropSnd.ShiftProof
