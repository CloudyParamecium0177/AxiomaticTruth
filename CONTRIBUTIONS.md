# Contributions and Verification

**Axiomatic Truth** · Belle L., project author and maintainer

[Seven papers](PAPERS.md) · [Mathematical results](RESULTS.md) · [Lean coverage](COVERAGE.md)

## Human and AI Contributions

This project grew out of a series of earlier investigations in logic by Belle L., who initiated and directed the project. AI systems made substantive and, in several instances, decisive contributions to the mathematical research, including the discovery of proofs, the development of alternative arguments, the formulation and proof of generalizations, and the Lean formalization.

### Original results and the v0.1.1 software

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

The table above preserves the record of the original investigations and the Lean library, including the academic exchanges recorded after the v0.1.1 tag. The title of IV there refers to the original counterexample. Its single-test classification has its own entry. These assessments apply to the stated results and versions.

### Further results in the seven papers

The maintainer reports the work and understanding in this table for the additions alone. The earlier entries continue to cover results already available in the library. In particular, the numeral equivalences, polynomial construction, witness criteria and PA and EA interpretations retain their earlier attribution.

| Paper and scope | Maintainer’s contributions | Understanding | External assessment of this version | AI review of this version | Lean evidence for this scope |
| --- | --- | --- | --- | --- | --- |
| [I](RESULTS.md#more-i) · Uniform omission and a common separating pair chosen before the interpretations | No direct mathematical contribution | U0 | No external endorsement | Independent same-family review | Partial. Bounded factorization for definable inputs is formalized. Uniform omission and the common pair have paper proofs. |
| [II](RESULTS.md#more-ii) · Additional witness and soundness results beyond the earlier entries | No direct mathematical contribution | U0 | No external endorsement | Independent same-family review | The existing witness theorems have Lean proofs under their stated hypotheses. The untyped extension for all closed terms, internal quantifier-free comparison and open-equation counterexample have paper proofs. |
| [III](RESULTS.md#more-iii) · Limits of coverage and of retaining a given predicate | No direct mathematical contribution | U0 | No external endorsement | Independent same-family review | The value-set criterion, the two examples without coverage and the converse for direct numeral closure have paper proofs. The library already formalizes the dense-environment criterion in its own coding. |
| [IV](RESULTS.md#more-iv) · Arithmetic extensions and the internal biconditional | No direct mathematical contribution | U0 | No external endorsement | Independent same-family review | The [4.24 supplement](papers/04-Rigidity-Lean/) proves all four assertions of Corollary 6 for the specified coding and family when there is no standard hit. The separate standard-hit observation is proved in the paper. |
| [V](RESULTS.md#more-v) · Prescribed sentences, exact traces and new witnesses | No direct mathematical contribution | U0 | No external endorsement | Independent same-family review | Paper proofs of Theorems 1 and 2. The library includes partial satisfaction and the arithmetic upper bound. |
| [VI](RESULTS.md#more-vi) · The five substitution conditions, disquotation criteria and separations | No direct mathematical contribution | U0 | No external endorsement | Independent same-family review | Partial. The library proves a substitution construction and sufficient update conditions. The general equivalences and separating examples have paper proofs. |
| [VII](RESULTS.md#more-vii) · Preservation along chains, stabilization for a given predicate and typed Boolean truth | Maintenance, coordination and problem formulation | U0 | No external endorsement | Same-family review | The [4.36 supplement](papers/07-Truth-in-Lean-Lean/) proves the chain criterion, the stable-table criterion and Boolean preservation for its syntax. The reduced-code comparison, general directed unions and Proposition 8 have paper proofs. |

AI systems contributed mathematical arguments and formalizations. The contribution statements in the papers give the division of work for each result. In particular, OpenAI models made the uniform witnesses in I explicit, developed the prescribed-trace and witness results in V, and proved the union results and wrote the Lean supplement in VII. The work with AI on VI included the criteria and separating examples. The maintainer’s approval of an edition records a publication decision. The understanding levels and verification evidence are reported separately.

## Priority and Acknowledgments

We acknowledge Cezary Cieśliński’s priority concerning the overlapping result; see C. Cieśliński, Nonconservativity of CT⁻ + PS over PA, arXiv:2612.11590.

In our research, Astra (an OpenAI AI model) obtained the factorial-based construction on 4 December 2026. The polynomial construction was subsequently proposed by Belle L. In a separate investigation, Belle L. also contributed to results concerning different numeral presentations and witness conventions.

We thank Bartosz Wcisło for drawing our attention to earlier results on outer disjunctions, bounded truth induction and propositional soundness, and for helpful discussions of closed-term witnesses and rigidity.

## Research and Review Standards

The project adopted *Research Standards in Mathematical Logic and Philosophy* (《数理逻辑与哲学研究规范》), dated 13 December 2026. Belle L. wrote all the source material for the handbook apart from the external works it cites. AI organized and condensed that material into the handbook.

The handbook covers research and argument, academic writing, the Moorean Reading Standard (MRS), artificial-prose review, mathematical verification and revision. It guided the final reading of the seven papers. The project also uses Elliot Glazer’s [*Mathematical Research Protocols*, second edition](https://github.com/elliotglazer/protocols/tree/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb) as a supplementary reference for mathematical verification.

The December 14 review included proof reconstruction, mathematical objections, revisions and a sequential reading of each paper by a reader who had not made its revisions. The AI readers belonged to the same model family. Earlier discussions and cross-family reviews in the original record concern the results indicated there. No expert endorsement or formal peer review of this edition is claimed.

Some final journal texts, original attributions and corrections have yet to be compared in full. Adoption of these standards supplies neither a proof of correctness nor a protocol certification. No Glazer level is claimed. The source checks and release evidence for A are incomplete, the automated cross-family checks of B have not been run, and the formal proofs cover only the stated parts of the mathematics.

## Formal Verification

### Axiomatic Truth in Lean v0.1.1

The library comprises two Lean developments using versions 4.24 and 4.36. The audited mathematical declarations depend only on the standard foundational axioms `propext`, `Classical.choice`, and `Quot.sound`, or subsets thereof.

For the rigidity counterexample, the Gödel-sentence construction provides a closed proof in Lean 4.24. The original iterated-reflection construction has a source theorem in Lean 4.36 and a conditional theorem for the specified program in Lean 4.24, with their correspondence documented separately.

Detailed theorem statements, verification records and reproduction instructions accompany the release.

### Supplements to IV and VII

The previous check of the supplements included compilation, inspection of transitive axioms and separate kernel replay in the two Lean environments. Replay of the safe declarations started from compiled external dependencies. Those dependencies and the underlying Lean systems remain trusted. Unsafe and partial declarations were outside that replay. The release preparation compared the files with the checked sources. It did not repeat the Lean builds or replay. A correspondence between the two arithmetic encodings does not supply a proof across kernels.

See the [statement-by-statement catalogue](RESULTS.md#paper-results) and [reproduction instructions](PAPERS.md#supplements).
