import PropSnd.Sequent

/-! Fixed schematic inferences. Each conclusion is compiled by `tautology`
and cut (modus ponens) to the primitive LK rules. -/
namespace PropSnd.Sequent
open Pattern

variable {α : Type u} (C : Calculus α)

theorem Rules.identity (p : α)
    : C.proves (C.imp p p) := by
  apply tautology C (n := 1) (Pattern.imp (.var 0) (.var 0)) [p].get
  intro v
  cases h0 : v 0 <;>
    simp [Pattern.val, Pattern.imp, *]

theorem Rules.reflexive (p : α)
    : C.proves (C.iff p p) := by
  apply tautology C (n := 1) (Pattern.iff (.var 0) (.var 0)) [p].get
  intro v
  cases h0 : v 0 <;>
    simp [Pattern.val, Pattern.imp, Pattern.iff, *]

theorem Rules.conjoin (p q : α)
    (h0 : C.proves p)
    (h1 : C.proves q)
    : C.proves (C.and p q) := by
  apply mp C _ h1
  apply mp C _ h0
  apply tautology C (n := 2) (Pattern.imp (.var 0) (Pattern.imp (.var 1) (Pattern.and (.var 0) (.var 1)))) [p, q].get
  intro v
  cases h0 : v 0 <;> cases h1 : v 1 <;>
    simp [Pattern.val, Pattern.imp, *]

theorem Rules.projLeft (p q : α)
    : C.proves (C.imp (C.and p q) p) := by
  apply tautology C (n := 2) (Pattern.imp (Pattern.and (.var 0) (.var 1)) (.var 0)) [p, q].get
  intro v
  cases h0 : v 0 <;> cases h1 : v 1 <;>
    simp [Pattern.val, Pattern.imp, *]

theorem Rules.projRight (p q : α)
    : C.proves (C.imp (C.and p q) q) := by
  apply tautology C (n := 2) (Pattern.imp (Pattern.and (.var 0) (.var 1)) (.var 1)) [p, q].get
  intro v
  cases h0 : v 0 <;> cases h1 : v 1 <;>
    simp [Pattern.val, Pattern.imp, *]

theorem Rules.injLeft (p q : α)
    : C.proves (C.imp p (C.or p q)) := by
  apply tautology C (n := 2) (Pattern.imp (.var 0) (Pattern.or (.var 0) (.var 1))) [p, q].get
  intro v
  cases h0 : v 0 <;> cases h1 : v 1 <;>
    simp [Pattern.val, Pattern.imp, Pattern.or, *]

theorem Rules.injRight (p q : α)
    : C.proves (C.imp q (C.or p q)) := by
  apply tautology C (n := 2) (Pattern.imp (.var 1) (Pattern.or (.var 0) (.var 1))) [p, q].get
  intro v
  cases h0 : v 0 <;> cases h1 : v 1 <;>
    simp [Pattern.val, Pattern.imp, Pattern.or, *]

theorem Rules.trans (p q r : α)
    (h0 : C.proves (C.imp p q))
    (h1 : C.proves (C.imp q r))
    : C.proves (C.imp p r) := by
  apply mp C _ h1
  apply mp C _ h0
  apply tautology C (n := 3) (Pattern.imp (Pattern.imp (.var 0) (.var 1)) (Pattern.imp (Pattern.imp (.var 1) (.var 2)) (Pattern.imp (.var 0) (.var 2)))) [p, q, r].get
  intro v
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
    simp [Pattern.val, Pattern.imp, *]

theorem Rules.start (e g p : α)
    (h0 : C.proves (C.imp e p))
    : C.proves (C.imp (C.and e g) p) := by
  apply mp C _ h0
  apply tautology C (n := 3) (Pattern.imp (Pattern.imp (.var 0) (.var 2)) (Pattern.imp (Pattern.and (.var 0) (.var 1)) (.var 2))) [e, g, p].get
  intro v
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
    simp [Pattern.val, Pattern.imp, *]

theorem Rules.edgeFwd (g p r : α)
    (h0 : C.proves (C.imp g p))
    (h1 : C.proves (C.imp g (C.iff p r)))
    : C.proves (C.imp g r) := by
  apply mp C _ h1
  apply mp C _ h0
  apply tautology C (n := 3) (Pattern.imp (Pattern.imp (.var 0) (.var 1)) (Pattern.imp (Pattern.imp (.var 0) (Pattern.iff (.var 1) (.var 2))) (Pattern.imp (.var 0) (.var 2)))) [g, p, r].get
  intro v
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
    simp [Pattern.val, Pattern.imp, Pattern.iff, *]

theorem Rules.edgeBack (g p r : α)
    (h0 : C.proves (C.imp g r))
    (h1 : C.proves (C.imp g (C.iff p r)))
    : C.proves (C.imp g p) := by
  apply mp C _ h1
  apply mp C _ h0
  apply tautology C (n := 3) (Pattern.imp (Pattern.imp (.var 0) (.var 2)) (Pattern.imp (Pattern.imp (.var 0) (Pattern.iff (.var 1) (.var 2))) (Pattern.imp (.var 0) (.var 1)))) [g, p, r].get
  intro v
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
    simp [Pattern.val, Pattern.imp, Pattern.iff, *]

theorem Rules.impossible (e g z v : α)
    (h0 : C.proves (C.imp (C.and e g) z))
    (h1 : C.proves (C.imp e (C.not z)))
    : C.proves (C.imp (C.and e g) v) := by
  apply mp C _ h1
  apply mp C _ h0
  apply tautology C (n := 4) (Pattern.imp (Pattern.imp (Pattern.and (.var 0) (.var 1)) (.var 2)) (Pattern.imp (Pattern.imp (.var 0) (Pattern.not (.var 2))) (Pattern.imp (Pattern.and (.var 0) (.var 1)) (.var 3)))) [e, g, z, v].get
  intro v
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;>
    simp [Pattern.val, Pattern.imp, *]

theorem Rules.rowGood (e g p : α)
    : C.proves (C.imp (C.and e (C.and g p)) p) := by
  apply tautology C (n := 3) (Pattern.imp (Pattern.and (.var 0) (Pattern.and (.var 1) (.var 2))) (.var 2)) [e, g, p].get
  intro v
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
    simp [Pattern.val, Pattern.imp, *]

theorem Rules.rowBad (e g p v : α)
    (h0 : C.proves (C.imp (C.and e g) v))
    : C.proves (C.imp (C.and e (C.and g p)) v) := by
  apply mp C _ h0
  apply tautology C (n := 4) (Pattern.imp (Pattern.imp (Pattern.and (.var 0) (.var 1)) (.var 3)) (Pattern.imp (Pattern.and (.var 0) (Pattern.and (.var 1) (.var 2))) (.var 3))) [e, g, p, v].get
  intro v
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;>
    simp [Pattern.val, Pattern.imp, *]

theorem Rules.orCases (g e p q : α)
    (h0 : C.proves (C.imp (C.and g p) e))
    (h1 : C.proves (C.imp (C.and g q) e))
    : C.proves (C.imp (C.and g (C.or p q)) e) := by
  apply mp C _ h1
  apply mp C _ h0
  apply tautology C (n := 4) (Pattern.imp (Pattern.imp (Pattern.and (.var 0) (.var 2)) (.var 1)) (Pattern.imp (Pattern.imp (Pattern.and (.var 0) (.var 3)) (.var 1)) (Pattern.imp (Pattern.and (.var 0) (Pattern.or (.var 2) (.var 3))) (.var 1)))) [g, e, p, q].get
  intro v
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;>
    simp [Pattern.val, Pattern.imp, Pattern.or, *]

theorem Rules.attach (p f : α)
    (h0 : C.proves p)
    : C.proves (C.imp f (C.and p f)) := by
  apply mp C _ h0
  apply tautology C (n := 2) (Pattern.imp (.var 0) (Pattern.imp (.var 1) (Pattern.and (.var 0) (.var 1)))) [p, f].get
  intro v
  cases h0 : v 0 <;> cases h1 : v 1 <;>
    simp [Pattern.val, Pattern.imp, *]

theorem Rules.finish (g c p : α)
    (h0 : C.proves (C.imp (C.and g c) p))
    (h1 : C.proves (C.imp p c))
    : C.proves (C.imp g (C.iff c p)) := by
  apply mp C _ h1
  apply mp C _ h0
  apply tautology C (n := 3) (Pattern.imp (Pattern.imp (Pattern.and (.var 0) (.var 1)) (.var 2)) (Pattern.imp (Pattern.imp (.var 2) (.var 1)) (Pattern.imp (.var 0) (Pattern.iff (.var 1) (.var 2))))) [g, c, p].get
  intro v
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
    simp [Pattern.val, Pattern.imp, Pattern.iff, *]

end PropSnd.Sequent
