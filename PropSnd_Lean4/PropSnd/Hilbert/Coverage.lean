import PropSnd.Hilbert.Reverse

/-!
# Round 2 (G6): the usual bounded-formula patterns in `BFormula`

The bounded induction schemes of this development range over the formulas of
`PropSnd.Arithmetic.BFormula` (de Bruijn variables; atoms `t = u`, `t < u`, `T(t)`;
`¬`, `∧`; `∃x < t`, with `t` outside the scope of `x`), and its terms
`BTerm` (variables, `0`, `S`, `+`, `×`). The papers use the language
`{0, S, +, ×, =}` with `T`, where `s < t` abbreviates `∃w (s + Sw = t)`, and
bounded quantifiers `∃x<t`, `∃x≤t`, `∀x<t`, `∀x≤t`.

This file gives every such pattern as a `BFormula` and proves its reading, for
an arbitrary predicate in the truth atom (`holdsRaw P`; the original `holds T`
is `holdsRaw (Ts T)`):

| paper pattern | `BFormula` | reading lemma |
|---|---|---|
| `α ∨ β` | `bOr α β` | `holdsRaw_bOr` |
| `α → β` | `bImp α β` | `holdsRaw_bImp` |
| `α ↔ β` | `bIff α β` | `holdsRaw_bIff` |
| `∀x<t α` | `bAllLt t α` | `holdsRaw_bAllLt` |
| `∃x≤t α` | `bExLe t α` | `holdsRaw_bExLe` |
| `∀x≤t α` | `bAllLe t α` | `holdsRaw_bAllLe` |
| `1 = S0` | `bOne` | `val_bOne` |
| `s < t :≡ ∃w<t (s + Sw = t)` | `bLtDef s t` | `holdsRaw_bLtDef` |

`bLtDef` is the paper's definition of `<` (core proof §1–2), here with the
witness bounded by `t`; its reading is the order of the model, the primitive
atom `less`. Terms are shifted under the new bound variable by `termShift`
(`termShift_val`).
-/

namespace PropSnd.Hilbert
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Weakening of a term to a context with one new variable in front. -/
def termShift : BTerm k → BTerm (k+1)
  | .var i => .var i.succ
  | .zero => .zero
  | .succ t => .succ (termShift t)
  | .add t u => .add (termShift t) (termShift u)
  | .mul t u => .mul (termShift t) (termShift u)

theorem termShift_eval (t : BTerm k) (x e : V) :
    (termShift t).compile.eval (adjoin x e) = t.compile.eval e := by
  induction t <;> simp [termShift, BTerm.compile, Nat.cast_succ, *]

theorem termShift_val (t : BTerm k) (x e : V) : (termShift t).val (adjoin x e) = t.val e :=
  termShift_eval t x e

def bOr (p q : BFormula k) : BFormula k := .neg (.conj (.neg p) (.neg q))
def bIff (p q : BFormula k) : BFormula k := .conj (bImp p q) (bImp q p)
def bExLe (t : BTerm k) (p : BFormula (k+1)) : BFormula k := .exLt (.succ t) p
def bAllLe (t : BTerm k) (p : BFormula (k+1)) : BFormula k := bAllLt (.succ t) p
def bOne : BTerm k := .succ .zero
/-- The paper's order atom: `s < t :≡ ∃w<t (s + Sw = t)`. -/
def bLtDef (s t : BTerm k) : BFormula k :=
  .exLt t (.eqt (.add (termShift s) (.succ (.var 0))) (termShift t))

variable {P : V → Prop} {e : V}

@[simp] theorem holdsRaw_bOr (p q : BFormula k) :
    (bOr p q).holdsRaw P e ↔ p.holdsRaw P e ∨ q.holdsRaw P e := by
  simp only [bOr, BFormula.holdsRaw]; tauto

@[simp] theorem holdsRaw_bImp (p q : BFormula k) :
    (bImp p q).holdsRaw P e ↔ (p.holdsRaw P e → q.holdsRaw P e) := by
  simp only [bImp, BFormula.holdsRaw]; tauto

@[simp] theorem holdsRaw_bIff (p q : BFormula k) :
    (bIff p q).holdsRaw P e ↔ (p.holdsRaw P e ↔ q.holdsRaw P e) := by
  simp only [bIff, BFormula.holdsRaw, holdsRaw_bImp]; tauto

@[simp] theorem holdsRaw_bAllLt (t : BTerm k) (p : BFormula (k+1)) :
    (bAllLt t p).holdsRaw P e ↔ ∀ x < t.val e, p.holdsRaw P (adjoin x e) := by
  simp [bAllLt, BFormula.holdsRaw]

@[simp] theorem holdsRaw_bExLe (t : BTerm k) (p : BFormula (k+1)) :
    (bExLe t p).holdsRaw P e ↔ ∃ x ≤ t.val e, p.holdsRaw P (adjoin x e) := by
  simp [bExLe, BFormula.holdsRaw, BTerm.val, BTerm.compile, lt_succ_iff_le]

@[simp] theorem holdsRaw_bAllLe (t : BTerm k) (p : BFormula (k+1)) :
    (bAllLe t p).holdsRaw P e ↔ ∀ x ≤ t.val e, p.holdsRaw P (adjoin x e) := by
  simp [bAllLe, BTerm.val, BTerm.compile, lt_succ_iff_le]

@[simp] theorem val_bOne : (bOne : BTerm k).val e = 1 := by
  simp [bOne, BTerm.val, BTerm.compile]

theorem holdsRaw_bLtDef (s t : BTerm k) :
    (bLtDef s t).holdsRaw P e ↔ s.val e < t.val e := by
  simp only [bLtDef, BFormula.holdsRaw]
  have sv := termShift_val (V := V) s
  have tv := termShift_val (V := V) t
  simp only [BTerm.val] at sv tv
  simp only [BTerm.val, BTerm.compile, Program.eval_plus, Program.eval_one, sv, tv]
  constructor
  · rintro ⟨w, -, h⟩
    rw [← h]
    exact lt_add_of_pos_right _ (by simp)
  · intro h
    obtain ⟨w, hw⟩ := le_iff_exists_add.mp (succ_le_iff_lt.mpr h)
    refine ⟨w, ?_, ?_⟩
    · rw [hw]; exact lt_add_of_pos_left w (by simp)
    · rw [hw]; simp [add_assoc, add_comm]

/-- The original reading of truth atoms (`T_s`) is covered by the same lemmas. -/
theorem holds_bLtDef (T : V → Prop) (s t : BTerm k) :
    (bLtDef s t).holds T e ↔ s.val e < t.val e :=
  (holds_iff_holdsRaw T _ e).trans (holdsRaw_bLtDef s t)

end PropSnd.Hilbert
