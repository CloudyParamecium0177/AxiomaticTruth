import PropSnd.NumeralRule.Tags
import PropSnd.Arithmetic.Induction

/-! Paper IV: bounded search for a fixed arithmetic test. The trigger
takes no truth predicate argument, and the result encodes 0 for no hit
and p+1 for the least hit p. The later transformation may use any such
test; instantiating the intended provability predicate is separate. -/
namespace PropSnd.NumeralRule.BoundedCutoff

open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic Program

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def step (test : Program) : Program :=
  .condEq acc .zero (.condEq (.call test k) .one (.plus k .one) .zero) acc

def scan (test : Program) : Program := loop .arg .zero .zero (step test)

def inclusive (test : Program) : Program := .call (scan test) (.plus .arg .one)

def active (test : Program) : Program := .condEq (inclusive test) .zero .zero .one

@[simp] theorem scan_zero (test : Program) : (scan test).eval (0:V) = 0 := by
  simp [scan,loop]

theorem scan_succ (test : Program) (n : V) :
    (scan test).eval (n+1) =
      if (scan test).eval n = 0 then (if test.eval n=1 then n+1 else 0)
      else (scan test).eval n := by
  simp [scan,loop,step,k,acc]

theorem scan_cases (test : Program) (n : V) :
    ((scan test).eval n=0 ∧ ∀ j<n, test.eval j ≠ 1) ∨
    (∃ p<n, (scan test).eval n=p+1 ∧ test.eval p=1 ∧ ∀ j<p, test.eval j≠1) := by
  induction n using paInd
  · arith_def
  · left
    simp
  · rename_i n ih
    rw [scan_succ]
    rcases ih with ⟨hz,hprev⟩ | ⟨p,hp,he,ht,hmin⟩
    · rw [if_pos hz]
      by_cases ht : test.eval n=1
      · exact Or.inr ⟨n,lt_add_one _,if_pos ht,ht,hprev⟩
      · left
        refine ⟨if_neg ht,?_⟩
        intro j hj
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with h | rfl
        · exact hprev _ h
        · exact ht
    · have hz : (scan test).eval n ≠ 0 := by rw [he]; simp
      rw [if_neg hz]
      exact Or.inr ⟨p,hp.trans (lt_add_one _),he,ht,hmin⟩

theorem scan_nohit (test : Program) (n : V) :
    (scan test).eval n=0 ↔ ∀ j<n, test.eval j≠1 := by
  rcases scan_cases test n with h | ⟨p,hp,he,ht,_⟩
  · exact ⟨fun _ => h.2, fun _ => h.1⟩
  · refine ⟨?_,?_⟩
    · rw [he]; simp
    · exact fun h => (h _ hp ht).elim

theorem inclusive_hit (test : Program) (n : V) :
    (active test).eval n=1 ↔ ∃ j≤n, test.eval j=1 := by
  simp [active,inclusive,scan_nohit,lt_succ_iff_le]

theorem inclusive_least (test : Program) (n p : V) :
    (inclusive test).eval n=p+1 ↔ p≤n ∧ test.eval p=1 ∧ ∀ j<p, test.eval j≠1 := by
  change (scan test).eval (n+1)=p+1 ↔ _
  rcases scan_cases test (n+1) with ⟨h0,hno⟩ | ⟨q,hq,he,hqhit,hqmin⟩
  · refine ⟨?_,?_⟩
    · rw [h0]; simp
    · exact fun h => (hno p (lt_succ_iff_le.mpr h.1) h.2.1).elim
  · refine ⟨?_,?_⟩
    · intro h
      have eq : q=p := add_right_cancel (he.symm.trans h)
      subst p
      exact ⟨lt_succ_iff_le.mp hq,hqhit,hqmin⟩
    · rintro ⟨_,hp,hpmin⟩
      have eq : q=p := by
        rcases lt_trichotomy q p with h | h | h
        · exact (hpmin _ h hqhit).elim
        · exact h
        · exact (hqmin _ h hp).elim
      rw [he,eq]

/-- This is the modular syntactic half, not truth preservation. -/
theorem paTaggedIdempotent (η test : Program) :
    𝗣𝗔 ⊢ PropSnd.NumeralRule.Tags.idempotenceSentence
      (PropSnd.NumeralRule.Tags.retractProgram η (active test)) :=
  PropSnd.NumeralRule.Tags.paIdempotent η (active test)

/-- Once the least hit is visible, increasing the arithmetic search bound
cannot select a different hit. -/
theorem inclusive_stable (test : Program) {m n p : V} (hmn : m≤n)
    (hm : (inclusive test).eval m=p+1) : (inclusive test).eval n=p+1 := by
  obtain ⟨hp,hc,hmin⟩ := (inclusive_least test m p).mp hm
  exact (inclusive_least test n p).mpr ⟨hp.trans hmn,hc,hmin⟩

theorem retract_of_no_hit (η test : Program) (s : V)
    (h : ∀ j≤s, test.eval j≠1) :
    (PropSnd.NumeralRule.Tags.retractProgram η (active test)).eval s = s := by
  have hn : (active test).eval s ≠ 1 := by
    intro he
    obtain ⟨j,hj,ht⟩ := (inclusive_hit test s).mp he
    exact h j hj ht
  rw [PropSnd.NumeralRule.Tags.retract_cases]
  exact if_neg (fun ht => hn ht.2)

end PropSnd.NumeralRule.BoundedCutoff
