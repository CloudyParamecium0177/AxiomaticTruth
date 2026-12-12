# Changes in v0.1.1

Updated contribution and acknowledgment documentation. Mathematical sources and dependencies are unchanged.

# Changes in v0.1.0

[Overview](README.md) · [Compatibility](guide/COMPATIBILITY.md)

First source distribution. For installation and verification,
see the [build guide](guide/BUILD.md).

## Mathematical structure

- **PA, Lean 4.36.** Local coding and bounded induction are available for
  an arbitrary unary predicate. The language comparison reaches
  Foundation's native bounded scheme. Bounded relational expansions and
  both directions of the DEF⁻/UTB⁻ classification use the modern
  arithmetic language. The independent 4.24 proof remains reproducible.
- **EA, 4.36.** One induction on the parsing of a spliced word supports
  the specialized syntax lemmas. The closing operations use free-variable
  conditions where those suffice. Value assignments and literal names
  share a standard-template disquotation theorem. The legal-domain,
  truth-transfer and comparison theorems recover the two formulas in
  Paper III.
- **Model theory, 4.36.** Initiality along elementary ω-chains is proved
  for arbitrary languages and bounding operators, independently of the
  arithmetic application.
- **Proof conversion, 4.36.** Existence transfer between two modern PA
  presentations is accompanied by a counterexample to reusing the same
  number and a bidirectional, verified program on the common coding.
- **Reflection, 4.24.** Base PA and internal finite extensions use one
  analysis of the ten rules and a guarded truth trace. The original
  no-REG result for the original predicate and old PA checker is retained.
- **Rigidity.** The test-independent part of the retraction is available
  separately. The Gödel marker gives a closed 4.24 theorem. The original
  Aω marker retains its 4.36 source theorem and 4.24 conditional conclusion.
  Neither construction has been substituted for the other.

## Source compatibility

- `PropSnd.Reflection.OldKernel.RuleReadout` now extends
  `LogicalReadout`. Construct it by field names or supply the parent
  record and axiom case, rather than relying on the previous positional
  `.mk` signature. [Field comparison](clients/424/Checks/OldFields.lean).
- `TruthLib.EAFixedGraphDisquotation.RawCS` has an additional implicit
  witness type `W`, normally inferred from `put`. The three explicit
  arguments are unchanged. Code using `@RawCS` or positional generated
  declarations may need adjustment. For value assignments set `W := V`.
  [Six-clause comparison](clients/436/Checks/OriginalCS.lean).
- The compatibility imports remain narrow. New work should use the
  [entry list](guide/API.md), not infer coverage from a default target.
  `SingleTest` is opt-in. No stable status is assigned to every
  transitive import, private helper or generated constructor.

## Reproduction and review

The archive includes the Light default build, the optional rigidity
entry, full Lean paper reproduction, independent clients and per-track
replay tools. The vendored Foundation subset retains its upstream license.
