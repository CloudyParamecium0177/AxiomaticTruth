# Contributions and Verification

**Axiomatic Truth in Lean**  
Maintainer: Belle L.

## Human and AI Contributions

This project grew out of a series of earlier investigations in logic by Belle L., who initiated and directed the project. AI systems made substantive and, in several instances, decisive contributions to the mathematical research, including the discovery of proofs, the development of alternative arguments, the formulation and proof of generalizations, and the Lean formalization.

### Contribution and Verification Record

| Result | Maintainer's contributions | Understanding | Expert review / academic exchange | AI review | Lean verification |
|---|---|---|---|---|---|
| I. Definable Elements and Uniform Truth | No direct mathematical contribution | U1 | None | Independent same-family review | Main results fully formalized and kernel-checked |
| II. Propositional Soundness and Bounded Truth Induction | Problem formulation, proof strategies, key proof techniques, proof exploration, major proof work, mathematical review, formalization and maintenance | U3 | Substantive examination of the overlapping result | Cross-family review of the core proof | Main results fully formalized and kernel-checked |
| III. Compositional Truth with Closed-Term Witnesses | Problem formulation, coordination and maintenance | U1 | Academic correspondence | Independent same-family review | Main results fully formalized and kernel-checked |
| IV. An Idempotent Counterexample to Rigidity in CT₀ | Problem formulation, key definitions, proof strategies, research direction, proof exploration, key proof techniques, partial proofs, mathematical review and maintenance | U2 | Academic discussion and mathematical objections | Cross-family review of the original proof | Main theorem fully formalized and kernel-checked |
| Single-test classification of rigidity | Formulation of the original rigidity problem | U1 | None | Independent same-family review | Fully formalized and kernel-checked |
| Other mathematical infrastructure and generalizations | Problem formulation, research direction and maintenance | U2 | None | Independent same-family review | Partially formalized |
| Construction and refactoring of the Lean library | Problem formulation, coordination and maintenance | U0 | None | Independent same-family review | See release validation |

Contributions, understanding levels and AI review classifications are reported by the maintainer.

### Understanding Levels

- **U0:** Not understood.
- **U1:** Statement understood.
- **U2:** Proof partially understood.
- **U3:** Proof understood.

These levels are the maintainer's self-assessment of mathematical understanding. Understanding a proof does not constitute a guarantee by the maintainer that it is free of errors.

## Priority and Acknowledgments

We acknowledge Cezary Cieśliński’s priority concerning the overlapping result; see C. Cieśliński, Nonconservativity of CT⁻ + PS over PA, arXiv:2612.11590.

In our research, Astra (an OpenAI AI model) obtained the factorial-based construction on 4 December 2026. The polynomial construction was subsequently proposed by Belle L. In a separate investigation, Belle L. also contributed to results concerning different numeral presentations and witness conventions.

We thank Bartosz Wcisło for drawing our attention to earlier results on outer disjunctions, bounded truth induction and propositional soundness, and for helpful discussions of closed-term witnesses and rigidity.

## Formal Verification

The library comprises two Lean developments using versions 4.24 and 4.36. The audited mathematical declarations depend only on the standard foundational axioms `propext`, `Classical.choice`, and `Quot.sound`, or subsets thereof.

For the rigidity counterexample, the Gödel-sentence construction provides a closed proof in Lean 4.24. The original iterated-reflection construction has a source theorem in Lean 4.36 and a conditional theorem for the specified program in Lean 4.24, with their correspondence documented separately.

Detailed theorem statements, verification records and reproduction instructions accompany the release.
