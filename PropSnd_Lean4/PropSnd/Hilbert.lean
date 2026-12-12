import PropSnd.Hilbert.Calculus
import PropSnd.Hilbert.Rules
import PropSnd.Hilbert.Certificate
import PropSnd.Hilbert.Outer
import PropSnd.Hilbert.Induction
import PropSnd.Hilbert.Beta
import PropSnd.Hilbert.Reverse
import PropSnd.Hilbert.Object
import PropSnd.Hilbert.Coverage
import PropSnd.Hilbert.Standard

/-!
# Round 2: the core proof for an arithmetized Hilbert calculus

Build with `lake build PropSnd.Hilbert`. This root is new in round 2 and is not
imported by the original root `PropSnd`; no original file is changed.

* `Calculus`, `Rules` — the Hilbert calculus, its arithmetization and derived rules (G1).
* `Certificate` — the selection certificate, display (1), for the Hilbert calculus (G1).
* `Outer` — clauses without soundness; exact outer disjunction from Hilbert Snd (G1).
* `Induction` — sequential and bounded induction from the clauses and (od); the
  translation `BFormula.compile`, its PA-provable totality and its correctness.
* `Beta`, `Reverse` — the β-table and the reverse implication by bounded truth
  induction on proof lines (G2).
* `Object` — the object theories and their deductive equivalences (G2, G3).
* `Coverage` — the usual bounded-formula patterns as `BFormula`s (G6).
* `Standard` — non-vacuity (G8): the expansion of `ℕ` by standard truth satisfies
  the six round-2 theories, which are therefore consistent. No main theorem
  imports this file.
-/
