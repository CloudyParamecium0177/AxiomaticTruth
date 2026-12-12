# Paper IV: which program does the theorem use?

[Overview](../README.md) · [Paper guide](PAPERS.md) · [Compatibility](COMPATIBILITY.md)

For the **existence theorem**, use the closed Lean 4.24 proof. For the
**specific test from the manuscript**, read both halves of the Aω
construction. The two programs share a retraction construction, but their
tests are different. To study the common construction alone, import
`PropSnd.Rigidity.SingleTest` (optional). The concrete proof files and
checks below require the reproduction profile.

## The claim and its quantifiers

Let E be PA with compositional truth for the primitive ¬, ∧, ∃ grammar,
successor-numeral witnesses, simultaneous regularity (REG), and bounded
truth induction. The flag in `NativeExistential.theory typed` controls only
the axiom that truth vanishes off sentence codes. Neither flag drops REG.

There is **one** standard parameter-free primitive recursive program ρ,
chosen before the models or the typing flag. PA proves its graph functional
and total, proves that it preserves sentence codes and fixes nonsentences,
and proves ρ(ρ(s)) = ρ(s). For each standard n, ρ fixes n, including its
image in any PA model. Under either typing convention:

- E proves the compositional clauses for T ∘ ρ. More generally, the
  substitution of the defined predicate for T preserves theorems of E.
- For every (M,U) satisfying E, (M,U ∘ ρ) satisfies E on the **same**
  arithmetic structure.
- E does not prove agreement on every internal sentence. One countable
  structure, predicate U and sentence e work for both typing choices:
  U(e) holds while U(ρ(e)) fails, with e above every standard numeral.

Thus fixing standard inputs is compatible with a failure of rigidity.
The relevant code is a model element, not a standard sentence exhibited
as a finite string.

## A. A closed proof in Lean 4.24

```sh
(set -e; cd PropSnd_Lean4
 lake build +PropSnd.NumeralRule.NativeExistentialMain:olean
 lake env lean -j1 -M4500 -DwarningAsError=true ../release-v0.1/reproduction/424/AuditIVNativeExistential20261211.lean)
```

The theorem is
`PropSnd.NumeralRule.NativeExistential.idempotent_counterexample`.
Its type has no hypothesis supplying a model, a marker or an arithmetic
upper bound.

1. `NativeExpanded.base` is the typed numeral theory with PropSnd and
   REG. `base_equiv` identifies its deductive strength with the regular
   CT₀ presentation used before the change of grammar.
2. `NativeExpanded.marker_exact` identifies existence of a test hit with
   existence of an internal proof of the lifted Gödel sentence for this
   expanded presentation. `marker_std` excludes standard hits.
   `marker_noHit_unprovable` excludes a proof of no hit in the relevant
   truth theory.
3. The verified retraction is conjugated by the syntactic duality
   involution to obtain literal primitive ∃. It does not merely relabel
   a universal clause as existential. `NativeExistential.countable_switch`
   supplies the separating expansion. `SingleTest.of_switch` gives the
   full conclusion for the selected program.

## B. The Aω test in the manuscript

```sh
(set -e; cd TruthLib
 lake build +TruthLib.RigidityArithmeticUpperTowerTraceArithmetic:olean \
   +TruthLib.RigidityArithmeticUpperTowerTraceEquivalence:olean \
   +TruthLib.RigidityArithmeticUpperSatProofReadUniversal:olean
 for p in AuditRigidityArithmeticUpperTowerExistence AuditRigidityArithmeticUpperTowerTraceArithmetic; do
   lake env lean -j1 -M4500 -DwarningAsError=true "../release-v0.1/reproduction/436/$p.lean"
 done)
(set -e; cd PropSnd_Lean4
 lake build +PropSnd.NumeralRule.NativeTraceDualMain:olean
 for p in AuditNativeLobObjectPR AuditNativeTraceDualMain; do
   lake env lean -j1 -M4500 -DwarningAsError=true "../release-v0.1/reproduction/424/$p.lean"
 done)
```

**Lean 4.36.** `TruthLib.RigidityFullReflection.omega` is the union of
the externally indexed finite stages starting from PA and adjoining full
uniform arithmetic reflection at each successor. `compactOmega_equiv`
compares what the full and compact unions prove, not their proof numbers.
For the witnessed presentation, `stageCutCon_equiv` proves in IΣ₁ that
absence of a hit is equivalent to consistency for that checker.

In `TruthLib.RigidityArithmeticUpper.Tower`:

- `countable_equivalent` finds a countable CT structure satisfying the
  same arithmetic sentences as the supplied model of this union. It does
  not expand that particular carrier.
- `arithmetic_upper` proves that an arithmetic sentence true in every
  `CountableCT` is provable in the union. This is an upper bound, not
  by itself a two-sided strength theorem for every CT₀ presentation.
- `countable_ct0_slot` supplies a countable marked model. The least
  successful input is a **packed proof and certificate** ⟪d,w⟫ for the
  designated contradiction test, not necessarily the least bare proof
  number d. `chosen_at` compares the marker and the cutoff at every index.
- `Trace.source` proves the closed proposition
  `ATPortableBounded.GroundTrace.Source`. It includes one countable
  carrier, arithmetic operations and induction, a truth reading and a
  distinguished least nonstandard hit.

**Lean 4.24.** `PropSnd.NumeralRule.NativeTrace.source_reversal` reads
that source, reconstructs the old arithmetic and obtains the reversal.
For the same hit b and a canonical prefix z, `dual_marked_reversal`
uses the separating code `dual (vectorSigma b z 1)`. It can change the
predicate on that carrier. The resulting declaration is

```lean
import PropSnd.NumeralRule.NativeTraceDualMain
#check PropSnd.NumeralRule.NativeTrace.chosen_idempotent_counterexample
```

Its explicit premise is `h : ATPortableBounded.GroundTrace.Source`.
The program is `chosenDual`, not the Gödel-test program of A. The trace
probe follows this proof's dependencies to the chosen program and
reversal and excludes substitution of the alternate marker. For the
claims that do not require the supplied source, see
`pa_chosenDual_idem` and `chosenDual_preserves`.

The other 4.24 probe, `AuditNativeLobObjectPR`, checks proof generation
at internal ranks. `NativeRankSource.rank_certificates` collects six
PA verifications, for Löb's argument, one direction of deduction,
distribution, STEP, its Ω specialization and LOW.
`NativeDeductive.paVerifiesDirection` covers either direction separately.
For example, STEP quantifies over internal i, K and sentence code w.
It says the PA checker accepts the generator's actual output on
⟪i,K,w⟫ for the specified target. Existence of some proof at each
standard rank would not suffice.

The two packages contain the same portable source proposition and its
supporting definitions, compared after normalizing local import prefixes.
This is a correspondence between separately checked arguments. The
4.24 kernel does **not** import the 4.36 proof, and the conditional theorem
is not a closed single-kernel proof for `chosenDual`. Part A is the
single-kernel proof of the main existential assertion.

## C. How far does the common theorem go?

For a program f, a hit is an input j with f(j) = 1. Write ρ for
`SingleTest.transform f`. Preservation and PA-provable idempotence do not
require a standard-input hypothesis. Now assume **no standard input hits**.

- `carrier_iff`: on a fixed countable PA carrier, a separating expansion
  exists iff the carrier has a CT₀ expansion and has an internal hit.
  The separating predicate need not be a preassigned expansion.
- `rigidity_iff`: for either typing choice, provability of rigidity in
  that theory is equivalent to provability of the arithmetic no-hit
  sentence there. This compares two derivability assertions; it is not
  a biconditional proved inside the theory.
- `counterexample_iff`: the full counterexample property for this ρ is
  equivalent to **nonprovability in CT₀** of the lifted no-hit sentence.
  Nonprovability in PA alone would not suffice.

These equivalences describe this particular family. They do not classify
all primitive recursive maps preserving a truth theory.
