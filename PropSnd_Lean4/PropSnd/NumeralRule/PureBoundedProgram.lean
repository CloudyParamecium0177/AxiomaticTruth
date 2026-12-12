import PropSnd.Arithmetic.Bounded
import PropSnd.NumeralRule.BoundedCutoff

/-! Model-internal decision program for fixed pure bounded syntax in the
old named-code toolchain. This is arithmetic, not CT evaluation, and
carries arbitrary internally coded valuations. -/
namespace PropSnd.NumeralRule
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def pureSyntax : BFormula k → Prop
  | .eqt _ _ | .less _ _ => True
  | .truth _ => False
  | .neg p | .exLt _ p => pureSyntax p
  | .conj p q => pureSyntax p ∧ pureSyntax q

def reject (p : Program) : Program := .condEq p .one .zero .one

@[simp] theorem reject_pass (p : Program) (e : V) :
    (reject p).eval e = 1 ↔ p.eval e ≠ 1 := by
  by_cases h : p.eval e = 1 <;> simp [reject,h]

def decideBounded : BFormula k → Program
  | .eqt t u => .testEq t.compile u.compile
  | .less t u => .testLt t.compile u.compile
  | .truth _ => .zero
  | .neg p => reject (decideBounded p)
  | .conj p q => .testAnd (decideBounded p) (decideBounded q)
  | .exLt t p =>
    reject (.allBelow (reject (.call (decideBounded p) (.plus .arg .one))) t.compile .arg)

theorem decideBounded_correct (T : V → Prop) (p : BFormula k) (hp : pureSyntax p) (e : V) :
    (decideBounded p).eval e = 1 ↔ p.holds T e := by
  induction p generalizing e with
  | eqt t u => simp [decideBounded,BFormula.holds,BTerm.val]
  | less t u => simp [decideBounded,BFormula.holds,BTerm.val]
  | truth t => exact False.elim hp
  | neg q ih => simp [decideBounded,BFormula.holds,ih hp e]
  | conj p q ihp ihq =>
    obtain ⟨hp,hq⟩ := hp
    simp [decideBounded,BFormula.holds,ihp hp e,ihq hq e]
  | exLt t q ih =>
    classical
    simp [decideBounded,BFormula.holds,BTerm.val,← adjoin_def, ih hp]

def unaryBoundedTest (p : BFormula 1) : Program :=
  .call (decideBounded p) (.plus (.pair .arg .zero) .one)

theorem unaryBoundedTest_correct (T : V → Prop) (p : BFormula 1) (hp : pureSyntax p) (x : V) :
    (unaryBoundedTest p).eval x = 1 ↔ p.holds T (adjoin x 0) := by
  simpa [unaryBoundedTest,adjoin_def] using decideBounded_correct T p hp (adjoin x 0)

theorem unaryBoundedTest_inclusive_least (T : V → Prop) (p : BFormula 1) (hp : pureSyntax p)
    (n q : V) :
    (BoundedCutoff.inclusive (unaryBoundedTest p)).eval n = q+1 ↔
      q ≤ n ∧ p.holds T (adjoin q 0) ∧ ∀ i < q, ¬p.holds T (adjoin i 0) := by
  simp only [BoundedCutoff.inclusive_least,ne_eq,unaryBoundedTest_correct T p hp]

end PropSnd.NumeralRule
