import PropSnd.Hilbert
import PropSnd.Hilbert.General
import PropSnd.Hilbert.ObjectBase
import PropSnd.Hilbert.NonVacuous
import PropSnd.Hilbert.Reflection
import PropSnd.Hilbert.Derived
import PropSnd.Hilbert.Polynomial
import PropSnd.Hilbert.PolySyntax
import PropSnd.Hilbert.PolyProofs
import PropSnd.Hilbert.PolyTruth
import PropSnd.Hilbert.TermTheories

/-!
# Round 3: aggregator

Build with `lake build PropSnd.Round3` (the default target `PropSnd` contains
neither round 2 nor round 3). This root imports all of round 2 and the round-3
modules.

* `Hilbert.General` — Lemma 3.1 for an arbitrary `Program` sentence constructor
  with (od), and arbitrary true/false sentence programs; Boolean clauses only.
* `Hilbert.ObjectBase` — `PAL` (EQ + PA in `L`), completeness `proveInPA` for theories
  containing it, readings of the single clauses, `FreeIn`, code injectivity.
* `Hilbert.NonVacuous` — G9: nonvacuous quantifier clause, (od) from it and Snd,
  `CSndNV ≊ CIndNV`, `CTSndNV ≊ CT0NV`.
* `Hilbert.Reflection` — Proposition 3.3: over PA + typing + Boolean clauses,
  `BPRef ≊ BInd` (`PropRef` and `IΔ₀(T)`).
* `Hilbert.Derived` — fixed derived rules of the round-2 calculus (pairing,
  exportation, ex falso, biconditional introduction).
* `Hilbert.Polynomial` — §4 term-pair recursion, cancellation, zero
  characterization, `R`, `A_i`, (poly-equality).
* `Hilbert.PolySyntax` — §4 formula codes `L(s⃗,r)`, `E_i`, `C_σ`, `D(σ)`, `B_a`;
  substitution identities.
* `Hilbert.PolyProofs` — §4 uniform internal proofs: projections from `L`, the
  repeated conjunction, (poly-selection-proof).
* `Hilbert.PolyTruth` — §4 model level: closed-term clauses, `A_=`, `R_=`,
  (poly-outer), `IΔ₀(T)`, `A_= ⇔ R_=`, and the β-table converse.
* `Hilbert.TermTheories` — Theorem 4.1: the object theories `CT⁻_term + Snd + A_=`,
  `CT⁻_term + Snd + R_=`, `CT_{0,term}` and their deductive equivalence; the same
  with nonvacuous quantifier clauses in all three theories (end of §4).
-/
