import Std

/-!
Concrete, named-variable syntax for the shift selectors. Substitution here
always inserts a closed numeral, so only shadowing by an equal binder matters.
The list connectives use the first element as their accumulator when nonempty.
The data in this file are ordinary Lean syntax trees and ordinary finite lists.
-/
namespace PropSnd.Syntax

inductive Term where
  | zero
  | var (v : Nat)
  | succ (t : Term)
  | add (t u : Term)
  | mul (t u : Term)

inductive Formula where
  | eqn (l r : Term)
  | bot
  | conj (f g : Formula)
  | disj (f g : Formula)
  | imp (f g : Formula)
  | exst (v : Nat) (body : Formula)

def Formula.top : Formula := .imp .bot .bot
def Formula.iff (f g : Formula) : Formula := .conj (.imp f g) (.imp g f)

def num : Nat → Term
  | 0 => .zero
  | n + 1 => .succ (num n)

def succN : Nat → Term → Term
  | 0, t => t
  | n + 1, t => .succ (succN n t)

def substTerm (x a : Nat) : Term → Term
  | .zero => .zero
  | .var y => if x = y then num a else .var y
  | .succ t => .succ (substTerm x a t)
  | .add t u => .add (substTerm x a t) (substTerm x a u)
  | .mul t u => .mul (substTerm x a t) (substTerm x a u)

def subst (x a : Nat) : Formula → Formula
  | .eqn l r => .eqn (substTerm x a l) (substTerm x a r)
  | .bot => .bot
  | .conj f g => .conj (subst x a f) (subst x a g)
  | .disj f g => .disj (subst x a f) (subst x a g)
  | .imp f g => .imp (subst x a f) (subst x a g)
  | .exst y f => if x = y then .exst y f else .exst y (subst x a f)

theorem substTerm_num (x a n : Nat) : substTerm x a (num n) = num n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Term.succ ih

theorem succN_num (s a : Nat) : succN s (num a) = num (s + a) := by
  induction s with
  | zero => simp [succN]
  | succ s ih => simp only [succN, Nat.succ_add, num, ih]

theorem substTerm_shift (x a s : Nat) :
    substTerm x a (succN s (.var x)) = num (s + a) := by
  induction s with
  | zero => simp [succN, substTerm]
  | succ s ih => simp only [succN, substTerm, Nat.succ_add, num, ih]

def Term.Avoids (x : Nat) : Term → Prop
  | .zero => True
  | .var y => x ≠ y
  | .succ t => Term.Avoids x t
  | .add t u => Term.Avoids x t ∧ Term.Avoids x u
  | .mul t u => Term.Avoids x t ∧ Term.Avoids x u

/-- The variable x has no free occurrence (occurrences bound by x are allowed). -/
def Formula.Avoids (x : Nat) : Formula → Prop
  | .eqn l r => l.Avoids x ∧ r.Avoids x
  | .bot => True
  | .conj f g => Formula.Avoids x f ∧ Formula.Avoids x g
  | .disj f g => Formula.Avoids x f ∧ Formula.Avoids x g
  | .imp f g => Formula.Avoids x f ∧ Formula.Avoids x g
  | .exst y f => x = y ∨ Formula.Avoids x f

def Closed (f : Formula) : Prop := ∀ x, f.Avoids x

theorem substTerm_of_avoids (x a : Nat) (t : Term) (h : t.Avoids x) :
    substTerm x a t = t := by
  induction t with
  | zero => rfl
  | var y => exact if_neg h
  | succ t ih => exact congrArg Term.succ (ih h)
  | add t u iht ihu => simp only [substTerm, iht h.1, ihu h.2]
  | mul t u iht ihu => simp only [substTerm, iht h.1, ihu h.2]

theorem subst_of_avoids (x a : Nat) (f : Formula) (h : f.Avoids x) :
    subst x a f = f := by
  induction f with
  | eqn l r => simp only [subst, substTerm_of_avoids x a l h.1,
      substTerm_of_avoids x a r h.2]
  | bot => rfl
  | conj f g ihf ihg => simp only [subst, ihf h.1, ihg h.2]
  | disj f g ihf ihg => simp only [subst, ihf h.1, ihg h.2]
  | imp f g ihf ihg => simp only [subst, ihf h.1, ihg h.2]
  | exst y f ih =>
    by_cases hxy : x = y
    · simp only [subst, if_pos hxy]
    · have hf : f.Avoids x := by
        cases h with
        | inl heq => exact False.elim (hxy heq)
        | inr hfree => exact hfree
      simp only [subst, if_neg hxy, ih hf]

def andList : List Formula → Formula
  | [] => Formula.top
  | f :: fs => fs.foldl Formula.conj f

def orList : List Formula → Formula
  | [] => .bot
  | f :: fs => fs.foldl Formula.disj f

private theorem subst_foldl (x a : Nat) (op : Formula → Formula → Formula)
    (hop : ∀ f g, subst x a (op f g) = op (subst x a f) (subst x a g))
    (fs : List Formula) (initial : Formula) :
    subst x a (fs.foldl op initial) = (fs.map (subst x a)).foldl op (subst x a initial) := by
  induction fs generalizing initial with
  | nil => rfl
  | cons f fs ih =>
    change subst x a (fs.foldl op (op initial f)) =
      (fs.map (subst x a)).foldl op (op (subst x a initial) (subst x a f))
    rw [ih, hop]

private theorem map_after {α β γ : Type} (f : α → β) (g : β → γ) (xs : List α) :
    (xs.map f).map g = xs.map (fun i => g (f i)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => exact congrArg (List.cons (g (f i))) ih

theorem subst_andList (x a : Nat) (fs : List Formula) :
    subst x a (andList fs) = andList (fs.map (subst x a)) := by
  cases fs with
  | nil => rfl
  | cons f fs => exact subst_foldl x a Formula.conj (fun _ _ => rfl) fs f

theorem subst_orList (x a : Nat) (fs : List Formula) :
    subst x a (orList fs) = orList (fs.map (subst x a)) := by
  cases fs with
  | nil => rfl
  | cons f fs => exact subst_foldl x a Formula.disj (fun _ _ => rfl) fs f

/-- Z_j is the atom 'numeral j equals numeral p'. -/
def Z (p j : Nat) : Formula := .eqn (num j) (num p)

def guard (p H x i : Nat) : Formula :=
  andList ((List.range H).map (fun s =>
    Formula.iff (.eqn (succN s (.var x)) (num p)) (Z p (s + i))))

def closedGuard (p H a i : Nat) : Formula :=
  andList ((List.range H).map (fun s =>
    Formula.iff (Z p (s + a)) (Z p (s + i))))

theorem subst_guard (p H x a i : Nat) :
    subst x a (guard p H x i) = closedGuard p H a i := by
  simp only [guard, closedGuard, subst_andList, map_after,
    Formula.iff, Z, subst, substTerm_num, substTerm_shift]

def matrix (p H b x : Nat) (payload : Nat → Formula) : Formula :=
  orList ((List.range b).map (fun i => .conj (guard p H x i) (payload i)))

def closedMatrix (p H b a : Nat) (payload : Nat → Formula) : Formula :=
  orList ((List.range b).map (fun i => .conj (closedGuard p H a i) (payload i)))

theorem subst_matrix (p H b x a : Nat) (payload : Nat → Formula)
    (h : ∀ i, Closed (payload i)) :
    subst x a (matrix p H b x payload) = closedMatrix p H b a payload := by
  have hp (i : Nat) : subst x a (payload i) = payload i :=
    subst_of_avoids x a (payload i) (h i x)
  simp only [matrix, closedMatrix, subst_orList, map_after,
    subst, subst_guard, hp]

/-- x_0 < numeral b, expanded with the fresh bound variable x_1. -/
def lessBound (b : Nat) : Formula :=
  .exst 1 (.eqn (.add (.var 0) (.succ (.var 1))) (num b))

def selectorBody (p H b : Nat) (payload : Nat → Formula) : Formula :=
  .conj (lessBound b) (matrix p H b 0 payload)

def selector (p H b : Nat) (payload : Nat → Formula) : Formula :=
  .exst 0 (selectorBody p H b payload)

theorem subst_lessBound (a b : Nat) :
    subst 0 a (lessBound b) =
      .exst 1 (.eqn (.add (num a) (.succ (.var 1))) (num b)) := by
  simp [lessBound, subst, substTerm, substTerm_num]

theorem subst_selectorBody (p H b a : Nat) (payload : Nat → Formula)
    (h : ∀ i, Closed (payload i)) :
    subst 0 a (selectorBody p H b payload) =
      .conj (.exst 1 (.eqn (.add (num a) (.succ (.var 1))) (num b)))
        (closedMatrix p H b a payload) := by
  change Formula.conj (subst 0 a (lessBound b)) (subst 0 a (matrix p H b 0 payload)) = _
  rw [subst_lessBound, subst_matrix p H b 0 a payload h]

private theorem avoids_num (v n : Nat) : (num n).Avoids v := by
  induction n with
  | zero => trivial
  | succ n ih => exact ih

private theorem avoids_succN (v s : Nat) (t : Term) (h : t.Avoids v) :
    (succN s t).Avoids v := by
  induction s with
  | zero => exact h
  | succ s ih => exact ih

private theorem avoids_foldl_map (v : Nat) (op : Formula → Formula → Formula)
    (mk : Nat → Formula) (hop : ∀ (f g : Formula), f.Avoids v → g.Avoids v → (op f g).Avoids v)
    (h : ∀ i, (mk i).Avoids v) (indices : List Nat) (f : Formula) (hf : f.Avoids v) :
    ((indices.map mk).foldl op f).Avoids v := by
  induction indices generalizing f with
  | nil => exact hf
  | cons i indices ih => exact ih (op f (mk i)) (hop _ _ hf (h i))

private theorem avoids_andList_map (v : Nat) (mk : Nat → Formula) (indices : List Nat)
    (h : ∀ i, (mk i).Avoids v) : (andList (indices.map mk)).Avoids v := by
  cases indices with
  | nil => exact ⟨True.intro, True.intro⟩
  | cons i indices =>
    exact avoids_foldl_map v Formula.conj mk
      (fun _ _ hf hg => ⟨hf, hg⟩) h indices (mk i) (h i)

private theorem avoids_orList_map (v : Nat) (mk : Nat → Formula) (indices : List Nat)
    (h : ∀ i, (mk i).Avoids v) : (orList (indices.map mk)).Avoids v := by
  cases indices with
  | nil => exact True.intro
  | cons i indices =>
    exact avoids_foldl_map v Formula.disj mk
      (fun _ _ hf hg => ⟨hf, hg⟩) h indices (mk i) (h i)

private theorem avoids_guard (v p H x i : Nat) (hx : v ≠ x) :
    (guard p H x i).Avoids v := by
  unfold guard
  apply avoids_andList_map
  intro s
  have hl : (Formula.eqn (succN s (.var x)) (num p)).Avoids v :=
    ⟨avoids_succN v s (.var x) hx, avoids_num v p⟩
  have hr : (Z p (s + i)).Avoids v := ⟨avoids_num v (s + i), avoids_num v p⟩
  exact ⟨⟨hl, hr⟩, ⟨hr, hl⟩⟩

/-- The formula supplied to the existential truth clause is a sentence. -/
theorem closed_selector (p H b : Nat) (payload : Nat → Formula)
    (h : ∀ i, Closed (payload i)) : Closed (selector p H b payload) := by
  intro v
  change v = 0 ∨ ((lessBound b).Avoids v ∧ (matrix p H b 0 payload).Avoids v)
  by_cases hv : v = 0
  · exact Or.inl hv
  · apply Or.inr
    constructor
    · change v = 1 ∨ ((v ≠ 0 ∧ v ≠ 1) ∧ (num b).Avoids v)
      by_cases hw : v = 1
      · exact Or.inl hw
      · exact Or.inr ⟨⟨hv, hw⟩, avoids_num v b⟩
    · unfold matrix
      apply avoids_orList_map
      intro i
      exact ⟨avoids_guard v p H 0 i hv, h i v⟩

/-- Finite lists of arbitrary closed formulas, including ones with quantifiers. -/
abbrev Sentence := { f : Formula // Closed f }

def payloadAt : List Sentence → Nat → Sentence
  | [], _ => ⟨.bot, fun _ => True.intro⟩
  | f :: _, 0 => f
  | _ :: fs, n + 1 => payloadAt fs n

def selectorOfList (p H : Nat) (fs : List Sentence) : Sentence :=
  ⟨selector p H fs.length (fun i => (payloadAt fs i).val),
    closed_selector p H fs.length _ (fun i => (payloadAt fs i).property)⟩

end PropSnd.Syntax
