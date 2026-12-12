import PropSnd.Arithmetic.Legality

namespace PropSnd.Arithmetic.Program
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def testEq (p q : Program) := condEq p q one zero
def testAnd (p q : Program) := condEq p one q zero
def testLt (p q : Program) := condEq (minus q p) zero zero one
def allStep (test : Program) := testAnd acc (call test (pair k par))
def allBelow (test n param : Program) := loop n param one (allStep test)

@[simp] theorem eqPass (p q : Program) (x : V) : (testEq p q).eval x=1 ↔ p.eval x=q.eval x := by
  by_cases h : p.eval x=q.eval x <;> simp [testEq,h]

@[simp] theorem andPass (p q : Program) (x : V) : (testAnd p q).eval x=1 ↔ p.eval x=1 ∧ q.eval x=1 := by
  by_cases h : p.eval x=1 <;> simp [testAnd,h]

@[simp] theorem ltPass (p q : Program) (x : V) : (testLt p q).eval x=1 ↔ p.eval x<q.eval x := by
  by_cases h : q.eval x ≤ p.eval x <;> simp [testLt,h,lt_of_not_ge,not_lt_of_ge]

@[simp] theorem allPass (test n param : Program) (x : V) :
    (allBelow test n param).eval x=1 ↔ ∀ i < n.eval x, test.eval ⟪i,param.eval x⟫=1 := by
  have aux (m a : V) :
      (recN one (allStep test)).eval ⟪m,a⟫=1 ↔ ∀ i < m, test.eval ⟪i,a⟫=1 := by
    induction m using paInd
    · arith_def
    case z => simp
    case step m ih =>
      rw [eval_rec_succ]
      simp only [allStep,andPass,acc,k,par,eval_fst,eval_snd,eval_arg,eval_call,eval_pair,
        pi₁_pair,pi₂_pair]
      constructor
      · rintro ⟨old,last⟩ i hi
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with h|rfl
        · exact (ih.mp old) i h
        · exact last
      · intro h; exact ⟨ih.mpr (fun i hi => h i (hi.trans (by simp))),h m (by simp)⟩
  exact aux _ _

/-- A primitive recursive sentence recognizer. -/
def sentenceTest : Program :=
  allBelow (testEq (replace (fst arg) zero (snd arg)) (snd arg)) (plus arg one) arg

@[simp] theorem sentencePass (f : V) : sentenceTest.eval f = 1 ↔ Code.Sent f := by
  simp [sentenceTest,lt_succ_iff_le,Code.sent_iff_bounded]

end PropSnd.Arithmetic.Program
