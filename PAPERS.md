# Seven papers on axiomatic truth

Belle L. · English manuscripts · Edition 1.0.0 · `papers-v1.0.0`

Each paper has its own bibliography and can be read independently. Page references below refer to the PDFs in this edition. The [mathematical catalogue](RESULTS.md) gives the hypotheses, conclusions and corresponding Lean declarations in detail.

[Files](papers/) · [BibTeX](papers/CITATIONS.bib) · [Compile the papers](papers/README.md#compilation) · [Checksums](papers/SHA256SUMS) · [Lean supplements](#supplements)

<a id="paper-i"></a>

### I. Definable Elements and Uniform Truth

[PDF](papers/01-Uniform-Truth.pdf) · [LaTeX](papers/01-Uniform-Truth.tex) · [Theorems 1 and 3 (pp. 2, 4)](papers/01-Uniform-Truth.pdf#page=2)

For a model of PA, uniform truth is definable in every $\mathsf{DEF}^{-}$ expansion exactly when the parameter-free arithmetically definable elements are cofinal. A single parameter-free formula works in all positive cases. In the negative direction, the candidate formula first determines a parameter-free arithmetically definable set. The section index, parameters and bounds on the relations then determine two separating points. The same pair works as the interpretations of the relations vary within those bounds. This order of quantifiers gives more than ruling out uniform satisfaction one interpretation at a time.

<a id="paper-ii"></a>

### II. Propositional Soundness and Bounded Truth Induction

[PDF](papers/02-PropSnd.pdf) · [LaTeX](papers/02-PropSnd.tex) · [§§1–6 and Appendices A–C. Theorems 1.1, 4.1, 5.1 and 6.1 (pp. 3, 8, 11, 16)](papers/02-PropSnd.pdf#page=3)

For numeral witnesses, propositional soundness is equivalent to bounded truth induction. Cezary Cieśliński has priority for the overlapping result. Without typing, induction applies to truth restricted to sentence codes. The distinction between full and nonvacuous quantifier clauses matters especially for reflection over PA in the original predicate. The factorial shift, iteration of term contexts and Horner numerals show which names suffice. With all closed terms as witnesses, a polynomial construction gives two equivalent supplements to soundness, one using conjunctions of equations and the other a restricted form of regularity.

<a id="paper-iii"></a>

### III. Compositional Truth with Closed-Term Witnesses

[PDF](papers/03-Closed-Terms.pdf) · [LaTeX](papers/03-Closed-Terms.tex) · [Theorems 1, 4 and 5 (pp. 2, 8, 10). Comparison identities in Proposition 7 (p. 12)](papers/03-Closed-Terms.pdf#page=2)

Over PA a parameter-free definition interprets a different witness convention. The new predicate can be made regular while preserving bounded induction. The general translation uses coverage, but the example with terms of even value shows how a change of representation can circumvent this requirement. Over EA the definitions work on the same arithmetic model. Of the two routes being compared, the one through the paper’s satisfaction relation requires an initial conversion to numeral witnesses.

<a id="paper-iv"></a>

### IV. An Arithmetical Criterion for Rigidity in Compositional Truth

[PDF](papers/04-Rigidity.pdf) · [LaTeX](papers/04-Rigidity.tex) · [Theorem 1 (p. 2) and Corollaries 6–8 (pp. 15–16)](papers/04-Rigidity.pdf#page=2)

There are three criteria for the single-test family when no standard input is a hit. Separation on a given countable arithmetic model is possible exactly when it admits the stipulated truth expansion and has an internal hit. The theory proves rigidity exactly when it proves that there is no hit. The program has all the counterexample properties exactly when the specified typed numeral theory cannot prove that there is no hit. The equivalence of provability persists on adding any set of arithmetic sentences. The original theory proves the biconditional itself only if it already proves the no-hit sentence.

<a id="paper-v"></a>

### V. Inductive Traces of Truth on Elementary End Extensions

[PDF](papers/05-Inductive-Traces.pdf) · [LaTeX](papers/05-Inductive-Traces.tex) · [Theorems 1 and 2 (p. 2). Witnesses in §6 (pp. 13–15)](papers/05-Inductive-Traces.pdf#page=2)

Let $D$ be an inductive set containing the elementary diagram in numeral form. Internal relative consistency at every standard stage of reflection is necessary and sufficient for a truth class containing $D$ on a proper elementary end extension of the same cardinality. To obtain $D$ as the exact trace one must also decide every old sentence. In the nonstandard case, whenever an inductive trace exists one can choose one containing an existential sentence with no numeral witness from the old domain. Prescribing the whole trace goes beyond bounding the arithmetic strength of the truth theory.

<a id="paper-vi"></a>

### VI. Substitution and Disquotation over Elementary Arithmetic

[PDF](papers/06-Substitution.pdf) · [LaTeX](papers/06-Substitution.tex) · [Theorems 5, 7, 9 and 11 (pp. 6, 9, 11, 14)](papers/06-Substitution.pdf#page=6)

The five equivalent conditions for internal substitution use induction in the language with a function symbol. Induction for its graph alone does not suffice. Disquotation for standard templates requires preservation of the type of the old parameter tuple and, for each applicable existential condition, a single update realizing it with the updated parameters. For a fixed class of closed terms there is a separate coverage criterion.

<a id="paper-vii"></a>

### VII. Axiomatic Truth in Lean

[PDF](papers/07-Truth-in-Lean.pdf) · [LaTeX](papers/07-Truth-in-Lean.tex) · [Theorems 2, 4 and 7 (pp. 5, 7, 9). Proposition 5 (p. 8) and Proposition 8 (p. 10)](papers/07-Truth-in-Lean.pdf#page=5)

Proof conversion in both directions preserves the end sequent and the internal list of extra axioms. Along an elementary ω-chain of PA models, preservation of bounded induction for every compatible family of predicates is equivalent to coverage of initial segments. For typed Boolean truth predicates a single sentence in an earlier model tests an entire table, so coverage is unnecessary. Without typing, values on nonsentences can encode a counterexample.

<a id="supplements"></a>

## Lean supplements

| Paper | Reproduction | Scope |
| --- | --- | --- |
| IV | [Lean 4.24.0](papers/04-Rigidity-Lean/README.md) | Corollary 6 for the formal family, including the distinction between equivalence of derivability and derivability of the biconditional. |
| VII | [Lean 4.36.0](papers/07-Truth-in-Lean-Lean/README.md) | Section 4, including the chain criterion, the stable-table equivalence and typed Boolean preservation. Proposition 8 is proved in the paper. |

Both supplements use a separate checkout of [software v0.1.1](https://github.com/CloudyParamecium0177/AxiomaticTruth/tree/ad6140882be91c3aa6c6eb2e1111b9c4554e0d18). The [original four-paper guide](release-v0.1/guide/PAPERS.md) retains the titles and numbering of the earlier manuscripts. Its fourth title refers to the original counterexample. The two Lean packages use different proof presentations. Consult [compatibility](release-v0.1/guide/COMPATIBILITY.md) before identifying results across them.

## Citation

Cite Belle L., the title as printed above, the paper number and edition 1.0.0 (2026). Include the repository name *AxiomaticTruth*, the version identifier `papers-v1.0.0` and, for a particular result, the theorem or section number. [BibTeX](papers/CITATIONS.bib) has one entry per paper. The [software citation](CITATION.cff) is separate.

The [licences for this edition](papers/README.md#scope-of-the-edition) cover the PDFs and LaTeX sources under CC BY 4.0 and the supplementary Lean files and scripts under Apache-2.0.
