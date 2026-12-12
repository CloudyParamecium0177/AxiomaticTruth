import PropSnd.Arithmetic.Schemata

/-!
# Round 2 (G1): an arithmetized Hilbert calculus

This file is new in round 2; no file of the original project is changed.

**The calculus.** Propositional formulas are the code syntax of the project:
`Code.neg` and `Code.and` are primitive and `A → B` is the fixed expansion
`¬(A ∧ ¬B)` (`Code.imp`). Every closed equation and every closed `∀`-formula
is a propositional letter, identified by literal code identity. The calculus
has finitely many axiom schemes and modus ponens:

* the three schemes of Rosser's system for `¬, ∧` (`Scheme.base`); with modus
  ponens they form a complete propositional calculus. Completeness is a
  literature fact and is used nowhere in this development;
* fifteen fixed classical tautology schemes (`Scheme.convenient`). They are the
  patterns behind `PropSnd.Sequent.Rules`, and `Scheme.tautology` checks by
  `decide` that every scheme of the calculus is a tautology.

**Coding.** A scheme is a `Pattern (Fin 4)`; its instance with parameters
`A, B, C, D` is the code `(Scheme.prog s).eval ⟪A,⟪B,⟪C,D⟫⟫⟫`. A proof from an
internal premise list `Γ` is an internal sequence `p` (Foundation's vector
coding). Every line `nth p i` must be a legal sentence code (`Code.Sent`) and
must be a scheme instance, an entry of `Γ`, or the conclusion of modus ponens
from two strictly earlier lines `nth p j` and `nth p l = (nth p j → nth p i)`.
`HProof Γ p f` says that `p` is such a proof whose last line is `f`. The
principle Snd uses `Γ = 0`, the empty list.

Everything is a predicate on an arbitrary model `V` of PA, so proofs, premise
lists and formulas may be nonstandard. `hproofDef` is the arithmetic formula
defining `HProof`, and `eval_hproofDef` shows that it defines it in every model.
-/

namespace PropSnd.Hilbert
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open PropSnd.Sequent (Pattern)

/-- An axiom scheme with at most four schematic letters. -/
abbrev Scheme := Pattern (Fin 4)

namespace Scheme

/-! ### The schemes -/

/-- Rosser's first scheme: `A → (A ∧ A)`. -/
def rosser₁ : Scheme := .imp (.var 0) (.and (.var 0) (.var 0))
/-- Rosser's second scheme: `(A ∧ B) → A`. -/
def rosser₂ : Scheme := .imp (.and (.var 0) (.var 1)) (.var 0)
/-- Rosser's third scheme: `(A → B) → (¬(B ∧ C) → ¬(C ∧ A))`. -/
def rosser₃ : Scheme :=
  .imp (.imp (.var 0) (.var 1)) (.imp (.not (.and (.var 1) (.var 2))) (.not (.and (.var 2) (.var 0))))

def identity : Scheme := .imp (.var 0) (.var 0)
def reflexive : Scheme := .iff (.var 0) (.var 0)
def conjoin : Scheme := .imp (.var 0) (.imp (.var 1) (.and (.var 0) (.var 1)))
def projRight : Scheme := .imp (.and (.var 0) (.var 1)) (.var 1)
def injLeft : Scheme := .imp (.var 0) (.or (.var 0) (.var 1))
def injRight : Scheme := .imp (.var 1) (.or (.var 0) (.var 1))
def trans : Scheme :=
  .imp (.imp (.var 0) (.var 1)) (.imp (.imp (.var 1) (.var 2)) (.imp (.var 0) (.var 2)))
def start : Scheme := .imp (.imp (.var 0) (.var 2)) (.imp (.and (.var 0) (.var 1)) (.var 2))
def edgeFwd : Scheme :=
  .imp (.imp (.var 0) (.var 1)) (.imp (.imp (.var 0) (.iff (.var 1) (.var 2))) (.imp (.var 0) (.var 2)))
def edgeBack : Scheme :=
  .imp (.imp (.var 0) (.var 2)) (.imp (.imp (.var 0) (.iff (.var 1) (.var 2))) (.imp (.var 0) (.var 1)))
def impossible : Scheme :=
  .imp (.imp (.and (.var 0) (.var 1)) (.var 2))
    (.imp (.imp (.var 0) (.not (.var 2))) (.imp (.and (.var 0) (.var 1)) (.var 3)))
def rowGood : Scheme := .imp (.and (.var 0) (.and (.var 1) (.var 2))) (.var 2)
def rowBad : Scheme :=
  .imp (.imp (.and (.var 0) (.var 1)) (.var 3)) (.imp (.and (.var 0) (.and (.var 1) (.var 2))) (.var 3))
def orCases : Scheme :=
  .imp (.imp (.and (.var 0) (.var 2)) (.var 1))
    (.imp (.imp (.and (.var 0) (.var 3)) (.var 1)) (.imp (.and (.var 0) (.or (.var 2) (.var 3))) (.var 1)))
def finish : Scheme :=
  .imp (.imp (.and (.var 0) (.var 1)) (.var 2))
    (.imp (.imp (.var 2) (.var 1)) (.imp (.var 0) (.iff (.var 1) (.var 2))))

/-- The complete base system (Rosser). -/
def base : List Scheme := [rosser₁, rosser₂, rosser₃]
/-- Fixed convenient tautology schemes. -/
def convenient : List Scheme :=
  [identity, reflexive, conjoin, projRight, injLeft, injRight, trans, start,
   edgeFwd, edgeBack, impossible, rowGood, rowBad, orCases, finish]
/-- All axiom schemes of the calculus. -/
def all : List Scheme := base ++ convenient

private theorem tautology_aux :
    ∀ s ∈ all, ∀ a b c d : Bool, s.val ![a, b, c, d] = true := by decide

/-- Every axiom scheme is a classical tautology (checked by evaluation). -/
theorem tautology {s : Scheme} (hs : s ∈ all) (v : Fin 4 → Bool) : s.val v = true := by
  have h := tautology_aux s hs (v 0) (v 1) (v 2) (v 3)
  have e : (![v 0, v 1, v 2, v 3] : Fin 4 → Bool) = v := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
  rwa [e] at h

/-! ### Compilation of schemes to arithmetic programs -/

/-- The four parameter positions of `⟪A,⟪B,⟪C,D⟫⟫⟫`. -/
def proj : Fin 4 → Program :=
  ![.fst .arg, .fst (.snd .arg), .fst (.snd (.snd .arg)), .snd (.snd (.snd .arg))]

/-- The program computing the instance of a scheme from its parameter tuple. -/
def prog : Scheme → Program
  | .var i => proj i
  | .not p => .neg (prog p)
  | .and p q => .conj (prog p) (prog q)

end Scheme

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- The parameter tuple `⟪A,⟪B,⟪C,D⟫⟫⟫`. -/
noncomputable def tuple (r : Fin 4 → V) : V := ⟪r 0, ⟪r 1, ⟪r 2, r 3⟫⟫⟫

/-- The components of a parameter code. -/
noncomputable def comp (t : V) (i : Fin 4) : V := (Scheme.proj i).eval t

@[simp] theorem comp_tuple (r : Fin 4 → V) : comp (tuple r) = r := by
  funext i
  match i with
  | ⟨0, _⟩ => simp [comp, tuple, Scheme.proj]
  | ⟨1, _⟩ => simp [comp, tuple, Scheme.proj]
  | ⟨2, _⟩ => simp [comp, tuple, Scheme.proj]
  | ⟨3, _⟩ => simp [comp, tuple, Scheme.proj]

theorem Scheme.prog_eval (s : Scheme) (t : V) :
    (Scheme.prog s).eval t = s.inst Code.conn (comp t) := by
  induction s with
  | var i => rfl
  | not p ih => simp only [Scheme.prog, Code.interp_neg, ih]; rfl
  | and p q ihp ihq => simp only [Scheme.prog, Code.interp_conj, ihp, ihq]; rfl

/-! ### Legal sentence codes under the connectives -/

open Code (Sent)

theorem neg_inj {a b : V} (h : Code.neg a = Code.neg b) : a = b := by
  unfold Code.neg at h
  exact (mul_left_inj' (by exact_mod_cast (by decide : (4:Nat) ≠ 0))).mp (add_right_cancel h)

theorem and_inj {a b c d : V} (h : Code.and a b = Code.and c d) : a = c ∧ b = d := by
  unfold Code.and at h
  exact pair_ext_iff.mp ((mul_left_inj' (by exact_mod_cast (by decide : (4:Nat) ≠ 0))).mp
    (add_right_cancel h))

theorem sent_neg_iff (p : V) : Sent (Code.neg p) ↔ Sent p :=
  ⟨fun h x r => neg_inj (by simpa using h x r), Code.sentNeg p⟩

theorem sent_and_iff (p q : V) : Sent (Code.and p q) ↔ Sent p ∧ Sent q := by
  refine ⟨fun h => ⟨fun x r => ?_, fun x r => ?_⟩, fun h => Code.sentAnd p q h.1 h.2⟩
  · exact (and_inj (by simpa using h x r)).1
  · exact (and_inj (by simpa using h x r)).2

theorem sent_imp_iff (p q : V) : Sent (Code.imp p q) ↔ Sent p ∧ Sent q := by
  change Sent (Code.neg (Code.and p (Code.neg q))) ↔ _
  rw [sent_neg_iff, sent_and_iff, sent_neg_iff]

/-- A scheme instance whose parameters are sentences is a sentence. -/
theorem sent_inst (s : Scheme) (r : Fin 4 → V) (h : ∀ i, Sent (r i)) :
    Sent (s.inst Code.conn r) := by
  induction s with
  | var i => exact h i
  | not p ih => exact Code.sentNeg _ ih
  | and p q ihp ihq => exact Code.sentAnd _ _ ihp ihq

/-! ### The proof predicate -/

/-- `a` is an instance of one of the axiom schemes. -/
def IsAxiom (a : V) : Prop := ∃ s ∈ Scheme.all, ∃ t : V, a = (Scheme.prog s).eval t

/-- `a` is an entry of the internal premise list `Γ`. -/
def IsPremise (Γ a : V) : Prop := ∃ j < len Γ, nth Γ j = a

/-- Line `i` of `p`, with content `a`, follows by modus ponens from earlier lines. -/
def IsMP (p i a : V) : Prop := ∃ j < i, ∃ l < i, nth p l = Code.imp (nth p j) a

def Justified (Γ p i a : V) : Prop := IsAxiom a ∨ IsPremise Γ a ∨ IsMP p i a

/-- Every line is a legal sentence code and is justified. -/
def HValid (Γ p : V) : Prop := ∀ i < len p, Sent (nth p i) ∧ Justified Γ p i (nth p i)

/-- `p` is a Hilbert proof of `f` from the premise list `Γ`. -/
def HProof (Γ p f : V) : Prop := HValid Γ p ∧ Ends p f

/-- Provability from the premise list `Γ`. `HPr 0 f` is provability from no premises. -/
def HPr (Γ f : V) : Prop := ∃ p, HProof Γ p f

/-! ### Arithmetic definitions -/

/-- The graph of `(a, b) ↦ (a → b)` on codes. -/
def impProg : Program := Program.imp (.fst .arg) (.snd .arg)

def axiomDef : List Scheme → Semisentence ℒₒᵣ 1
  | [] => ⊥
  | s :: ss => “a. ∃ t, !(Scheme.prog s).graph a t” ⋎ axiomDef ss

def premiseDef : Semisentence ℒₒᵣ 2 := “a g. ∃ n, !lenDef n g ∧ ∃ j < n, !nthDef a g j”

def mpDef : Semisentence ℒₒᵣ 3 :=
  “a p i. ∃ j < i, ∃ l < i, ∃ x y, !nthDef x p j ∧ !nthDef y p l ∧ !(binaryApp impProg) y x a”

def lineDef : Semisentence ℒₒᵣ 4 :=
  “a g p i. !sentenceDef a ∧ (!(axiomDef Scheme.all) a ∨ !premiseDef a g ∨ !mpDef a p i)”

def hvalidDef : Semisentence ℒₒᵣ 2 :=
  “g p. ∀ n, !lenDef n p → ∀ i < n, ∀ a, !nthDef a p i → !lineDef a g p i”

/-- `HProof Γ p f`, as a formula of the arithmetic language with free variables `Γ, p, f`. -/
def hproofDef : Semisentence ℒₒᵣ 3 := “g p f. !hvalidDef g p ∧ !endsDef p f”

@[simp] theorem eval_impProg (x : V) : impProg.eval x = Code.imp (π₁ x) (π₂ x) := by
  simp [impProg]

theorem eval_axiomDef (ss : List Scheme) (v : Fin 1 → V) :
    Semiformula.Evalbm V v (axiomDef ss) ↔ ∃ s ∈ ss, ∃ t, v 0 = (Scheme.prog s).eval t := by
  induction ss with
  | nil => simp [axiomDef]
  | cons s ss ih =>
    simp [axiomDef, ih, (Program.impl (V := V) (Scheme.prog s)).spec.iff]

@[simp] theorem eval_premiseDef (v : Fin 2 → V) :
    Semiformula.Evalbm V v premiseDef ↔ IsPremise (v 1) (v 0) := by
  simp [premiseDef, IsPremise, eq_comm]

@[simp] theorem eval_mpDef (v : Fin 3 → V) :
    Semiformula.Evalbm V v mpDef ↔ IsMP (v 1) (v 2) (v 0) := by
  simp [mpDef, IsMP]

@[simp] theorem eval_lineDef (v : Fin 4 → V) :
    Semiformula.Evalbm V v lineDef ↔ Sent (v 0) ∧ Justified (v 1) (v 2) (v 3) (v 0) := by
  simp [lineDef, Justified, IsAxiom, eval_axiomDef]

@[simp] theorem eval_hvalidDef (v : Fin 2 → V) :
    Semiformula.Evalbm V v hvalidDef ↔ HValid (v 0) (v 1) := by
  simp [hvalidDef, HValid]

@[simp] theorem eval_hproofDef (v : Fin 3 → V) :
    Semiformula.Evalbm V v hproofDef ↔ HProof (v 0) (v 1) (v 2) := by
  simp [hproofDef, HProof]

instance hprDefinable : Language.DefinableRel ℒₒᵣ (HPr (V := V)) :=
  (show DefinedRel (HPr (V := V)) (“g f. ∃ p, !hproofDef g p f” : Semisentence ℒₒᵣ 2) from
    ⟨by intro v; simp [HPr]⟩).to_definable

end PropSnd.Hilbert
