# Axiomatic Truth in Lean · v0.1.1

See the [build guide](release-v0.1/guide/BUILD.md) for installation.

With the pinned tools installed, run `python3 build.py 436` for modern
TruthLib or `python3 build.py 424` for legacy PropSnd. Both commands
default to **Light**. The archive also includes the full Lean reproduction
scope for the four papers; the manuscripts are not part of the archive.
The two packages use separate Lean toolchains and proof checkers.

Maintained by Belle L. The original software and technical documentation
are licensed under [Apache-2.0](LICENSE); see [NOTICE](NOTICE) and the
[upstream sources](release-v0.1/THIRD_PARTY.md).

AI systems made substantial contributions to the mathematical research
and, in several cases, made decisive contributions.

## Main Mathematical Results

Over PA with typed numeral-witness compositional truth, propositional
soundness is equivalent to bounded truth induction. Neither direction
assumes regularity.
A primitive recursive idempotent preserves every regular numeral CT₀
expansion and fixes all standard codes, but changes truth at a sentence
in a countable model.

- [Mathematical results](RESULTS.md): statements of the principal theorems and their Lean references.
- [Infrastructure coverage](COVERAGE.md): facilities available in v0.1.1 and where their scope ends.
- [API guide](release-v0.1/guide/API.md): public imports and worked examples.
- [Paper reproduction](release-v0.1/guide/PAPERS.md): formal statements and reproduction commands for the four papers.

See the [library overview](release-v0.1/README.md) for the two tracks.

For software citation and formalization scope, see
[CITATION.cff](CITATION.cff) and [formalization.yaml](formalization.yaml).
