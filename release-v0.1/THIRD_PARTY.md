# Sources and acknowledgments

[Overview](README.md) · [Build and dependency locks](guide/BUILD.md)

The [project license](../LICENSE) covers the original software and
technical documentation. These notices identify the upstream materials,
which retain their own licenses and attribution. The mathematical
manuscripts are separate from this distribution.

## Software

Both packages use Lean 4 and Lake, together with the mathlib community's
library. They use different revisions of **Formalized Formal Logic**
(Foundation). The modern Foundation [citation record](https://github.com/FormalizedFormalLogic/Foundation/blob/1a233b4f9b1ca44146563c55fa36c5567dd9fab9/CITATION.cff)
credits Shogo Saitou and Mashū Noguchi. Foundation supplies first-order
logic, arithmetic, formalized syntax and proof relations.

| Track | Source at the selected revision | Use |
|---|---|---|
| 4.24.0 | [Foundation](https://github.com/FormalizedFormalLogic/Foundation/tree/f830b90e00de1777125bd78d3f60a5ddfe247b70) | Vendored subset: 106 unmodified Lean files and the original [Apache 2.0 license](../PropSnd_Lean4/vendor/Foundation/LICENSE). The [Lake configuration](../PropSnd_Lean4/vendor/Foundation/lakefile.toml) is local; see the [source note](../PropSnd_Lean4/vendor/Foundation/SOURCE.md). |
| 4.24.0 | [mathlib](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) | Arithmetic, computability and Lean support for the vendored Foundation and project. |
| 4.36.0 | [Foundation](https://github.com/FormalizedFormalLogic/Foundation/tree/1a233b4f9b1ca44146563c55fa36c5567dd9fab9) | Native arithmetic structures, model theory, internal syntax, provability, reflection and incompleteness. |
| 4.36.0 | [AlphaCentauri](https://github.com/FormalizedFormalLogic/AlphaCentauri/tree/06898f01439fb337a4d5942f8516a79013627c7f) | Definable elements, elementary chains, EA arithmetic and coding, proof theory and reflection. |
| 4.36.0 | [Concatenation](https://github.com/FormalizedFormalLogic/Concatenation/tree/1680c0a4ec6e696fa80b3292362c14c9987fdcad) | Bijective binary operations, used for [leading-one string codes](../TruthLib/TruthLib/EAStrings.lean). |
| 4.36.0 | [mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | Mathematical foundations, computability and Lean tooling. |

Only the specified Foundation subset is vendored here. The
[4.24 lock](../PropSnd_Lean4/lake-manifest.json) and
[4.36 lock](../TruthLib/lake-manifest.json) enumerate direct and
transitive packages, URLs and resolved revisions. Consult those revisions
for the terms and notices of each external dependency. The locks are part
of the reproducibility record, not a list of all people who contributed
to those projects. No upstream endorsement is implied.

## Mathematical context

Selected references from the four manuscripts, grouped by the question
they inform. These are scholarly acknowledgments, not additional Lean
axioms or assertions of priority.

- **Definability.** M. Łełyk and B. Wcisło, [*Universal properties of
  truth*](https://arxiv.org/abs/2304.00370v1), especially Question 8 in
  the cited preprint; S. T. Smith, [*Extendible sets in Peano
  arithmetic*](https://doi.org/10.1090/S0002-9947-1989-0946223-4).
- **Propositional soundness.** C. Cieśliński, [*Deflationary truth and
  pathologies*](https://doi.org/10.1007/s10992-010-9128-4), including
  the bounded-formula method traced there to Kotlarski; C. Cieśliński,
  M. Łełyk and B. Wcisło, [*The two halves of disjunctive
  correctness*](https://arxiv.org/abs/2108.13718v1), on outer
  disjunctions and sequential induction; B. Wcisło, [*Compositional truth
  with propositional tautologies and quantifier-free
  correctness*](https://doi.org/10.1007/s00153-023-00893-3).
- **Bounded induction and coding.** A. Enayat and F. Pakhomov,
  [*Truth, disjunction, and induction*](https://doi.org/10.1007/s00153-018-0657-9),
  Lemma 4.2, for the piecewise coding criterion; B. Wcisło and M. Łełyk,
  [*Notes on bounded induction for the compositional truth
  predicate*](https://doi.org/10.1017/S1755020316000368).
- **Reflection, satisfaction and rigidity.** M. Łełyk, [*Model theory
  and proof theory of the global reflection
  principle*](https://doi.org/10.1017/jsl.2022.39); L. D. Beklemishev,
  *A simplified proof of arithmetical completeness theorem for
  provability logic GLP*, Proceedings of the Steklov Institute of
  Mathematics 274 (2011), 25–33.
