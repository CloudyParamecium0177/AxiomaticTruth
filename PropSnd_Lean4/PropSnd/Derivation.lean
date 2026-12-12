import Std

/-! Propositional natural deduction and the finite selection argument.

Derivations are data. A derivation may use the same assumption more than once.
Rows are distinguished by position, so their payloads may be identical.
-/

namespace PropSnd

universe u v

inductive Form (α : Type u) where
  | atom (a : α)
  | bot
  | conj (p q : Form α)
  | disj (p q : Form α)
  | imp (p q : Form α)
  deriving DecidableEq, Repr

namespace Form

def neg (p : Form α) : Form α := p.imp .bot
def top : Form α := .imp .bot .bot
def iff (p q : Form α) : Form α := (p.imp q).conj (q.imp p)

end Form

/-- Ordinary intuitionistic natural deduction with explicit left weakening. -/
inductive ND {α : Type u} : List (Form α) → Form α → Type u where
  | hyp {Γ : List (Form α)} {p : Form α} : p ∈ Γ → ND Γ p
  | wk {Γ : List (Form α)} {p q : Form α} : ND Γ p → ND (q :: Γ) p
  | impI {Γ : List (Form α)} {p q : Form α} : ND (p :: Γ) q → ND Γ (.imp p q)
  | impE {Γ : List (Form α)} {p q : Form α} : ND Γ (.imp p q) → ND Γ p → ND Γ q
  | conjI {Γ : List (Form α)} {p q : Form α} : ND Γ p → ND Γ q → ND Γ (.conj p q)
  | conjL {Γ : List (Form α)} {p q : Form α} : ND Γ (.conj p q) → ND Γ p
  | conjR {Γ : List (Form α)} {p q : Form α} : ND Γ (.conj p q) → ND Γ q
  | disjL {Γ : List (Form α)} {p q : Form α} : ND Γ p → ND Γ (.disj p q)
  | disjR {Γ : List (Form α)} {p q : Form α} : ND Γ q → ND Γ (.disj p q)
  | disjE {Γ : List (Form α)} {p q r : Form α} : ND Γ (.disj p q) → ND (p :: Γ) r → ND (q :: Γ) r → ND Γ r
  | botE {Γ : List (Form α)} {p : Form α} : ND Γ .bot → ND Γ p

namespace ND

variable {α : Type u} {Γ : List (Form α)} {p q r : Form α}

def here : ND (p :: Γ) p := .hyp (.head _)

def ofClosed (d : ND [] p) : {Δ : List (Form α)} → ND Δ p
  | [] => d
  | _ :: Δ => .wk (ofClosed d (Δ := Δ))

def iffRefl : ND Γ (p.iff p) := .conjI (.impI here) (.impI here)

def iffSymm (d : ND Γ (p.iff q)) : ND Γ (q.iff p) :=
  .conjI (.conjR d) (.conjL d)

def iffTrans (d : ND Γ (p.iff q)) (e : ND Γ (q.iff r)) : ND Γ (p.iff r) :=
  .conjI
    (.impI (.impE (.wk (.conjL e)) (.impE (.wk (.conjL d)) here)))
    (.impI (.impE (.wk (.conjR d)) (.impE (.wk (.conjR e)) here)))

end ND

/-- The concrete list connectives take the first item as accumulator. -/
def allOf {ι : Type v} (f : ι → Form α) : List ι → Form α
  | [] => .top
  | x :: xs => (xs.map f).foldl Form.conj (f x)

def anyOf {ι : Type v} (f : ι → Form α) : List ι → Form α
  | [] => .bot
  | x :: xs => (xs.map f).foldl Form.disj (f x)

variable {α : Type u} {ι : Type v} {Γ : List (Form α)}

private def allFoldIntro (f : ι → Form α) :
    (xs : List ι) → (p : Form α) → ND Γ p →
      (∀ i : Fin xs.length, ND Γ (f (xs.get i))) →
        ND Γ ((xs.map f).foldl Form.conj p)
  | [], _, hp, _ => hp
  | x :: xs, p, hp, proofs =>
      allFoldIntro f xs (p.conj (f x)) (.conjI hp (proofs ⟨0, Nat.zero_lt_succ _⟩))
        (fun i => proofs i.succ)

def allOfIntro (f : ι → Form α) :
    (xs : List ι) → (∀ i : Fin xs.length, ND Γ (f (xs.get i))) → ND Γ (allOf f xs)
  | [], _ => .impI ND.here
  | x :: xs, proofs => allFoldIntro f xs (f x) (proofs ⟨0, Nat.zero_lt_succ _⟩) (fun i => proofs i.succ)

/-- Project the accumulator and each indexed conjunct from the entire fold. -/
private def allFoldGet (f : ι → Form α) :
    (xs : List ι) → (p : Form α) → ND Γ ((xs.map f).foldl Form.conj p) →
      ND Γ p × (∀ i : Fin xs.length, ND Γ (f (xs.get i)))
  | [], _, hp => ⟨hp, fun i => Fin.elim0 i⟩
  | x :: xs, p, d =>
      let rest := allFoldGet f xs (p.conj (f x)) d
      ⟨.conjL rest.1, Fin.cases (motive := fun j => ND Γ (f ((x :: xs).get j)))
        (.conjR rest.1) rest.2⟩

def allOfGet (f : ι → Form α) :
    (xs : List ι) → (i : Fin xs.length) → ND Γ (allOf f xs) → ND Γ (f (xs.get i))
  | [], i, _ => Fin.elim0 i
  | x :: xs, i, d =>
      let rest := allFoldGet f xs (f x) d
      Fin.cases (motive := fun j => ND Γ (f ((x :: xs).get j)))
        rest.1 rest.2 i

/-- Inject either the accumulator or a specified indexed disjunct. -/
private def anyFoldIntro (f : ι → Form α) :
    (xs : List ι) → (p : Form α) →
      (ND Γ p → ND Γ ((xs.map f).foldl Form.disj p)) ×
        (∀ i : Fin xs.length, ND Γ (f (xs.get i)) → ND Γ ((xs.map f).foldl Form.disj p))
  | [], _ => ⟨id, fun i => Fin.elim0 i⟩
  | x :: xs, p =>
      let rest := anyFoldIntro f xs (p.disj (f x))
      ⟨fun d => rest.1 (.disjL d),
        Fin.cases (motive := fun j => ND Γ (f ((x :: xs).get j)) →
                  ND Γ ((xs.map f).foldl Form.disj (p.disj (f x))))
          (fun d => rest.1 (.disjR d)) rest.2⟩

def anyOfIntro (f : ι → Form α) :
    (xs : List ι) → (i : Fin xs.length) → ND Γ (f (xs.get i)) → ND Γ (anyOf f xs)
  | [], i => Fin.elim0 i
  | x :: xs, i =>
      let rest := anyFoldIntro f xs (f x)
      Fin.cases (motive := fun j => ND Γ (f ((x :: xs).get j)) → ND Γ (anyOf f (x :: xs)))
        rest.1 rest.2 i

private def joinCases {p q r : Form α} (pCase : ND Γ (p.imp r)) (qCase : ND Γ (q.imp r)) :
    ND Γ ((p.disj q).imp r) :=
  .impI (.disjE ND.here
    (.impE (.wk (.wk pCase)) ND.here)
    (.impE (.wk (.wk qCase)) ND.here))

private def anyFoldElim {r : Form α} (f : ι → Form α) :
    (xs : List ι) → (p : Form α) → ND Γ (p.imp r) →
      (∀ i : Fin xs.length, ND Γ ((f (xs.get i)).imp r)) →
        ND Γ (((xs.map f).foldl Form.disj p).imp r)
  | [], _, hp, _ => hp
  | x :: xs, p, hp, branches =>
      anyFoldElim f xs (p.disj (f x)) (joinCases hp (branches ⟨0, Nat.zero_lt_succ _⟩)) (fun i => branches i.succ)

/-- Discharge a disjunction by a proof of the same conclusion from each disjunct. -/
def anyOfElimImp {r : Form α} (f : ι → Form α) :
    (xs : List ι) → (∀ i : Fin xs.length, ND Γ ((f (xs.get i)).imp r)) →
      ND Γ ((anyOf f xs).imp r)
  | [], _ => .impI (.botE ND.here)
  | x :: xs, branches => anyFoldElim f xs (f x) (branches ⟨0, Nat.zero_lt_succ _⟩) (fun i => branches i.succ)

def rowForm (row : Form α × Form α) : Form α := row.1.conj row.2

def matrix (rows : List (Form α × Form α)) : Form α := anyOf rowForm rows

/-- If the selected guard has a closed proof and a common hypothesis rules out
every other guard, the disjunction of guarded payloads is equivalent to the
selected payload under that hypothesis. -/
def matrixProof (H : Form α) (rows : List (Form α × Form α)) (i : Fin rows.length)
    (good : ND [] (rows.get i).1)
    (bad : ∀ j : Fin rows.length, j ≠ i → ND [H] (rows.get j).1.neg) :
    ND [] (H.imp ((matrix rows).iff (rows.get i).2)) :=
  .impI (.conjI forward backward)
where
  forward : ND [H] ((matrix rows).imp (rows.get i).2) :=
    anyOfElimImp rowForm rows fun j =>
      if h : j = i then
        by subst j; exact .impI (.conjR ND.here)
      else
        .impI (.botE (.impE (.wk (bad j h)) (.conjL ND.here)))
  backward : ND [H] ((rows.get i).2.imp (matrix rows)) :=
    .impI (anyOfIntro rowForm rows i (.conjI (ND.ofClosed good) ND.here))

end PropSnd
