# Axiomatic truth · Seven papers

Belle L. · Edition 1.0.0 (2026) · `papers-v1.0.0`

| Paper | Title | Files |
| --- | --- | --- |
| I | Definable Elements and Uniform Truth | [PDF](01-Uniform-Truth.pdf) · [TeX](01-Uniform-Truth.tex) |
| II | Propositional Soundness and Bounded Truth Induction | [PDF](02-PropSnd.pdf) · [TeX](02-PropSnd.tex) |
| III | Compositional Truth with Closed-Term Witnesses | [PDF](03-Closed-Terms.pdf) · [TeX](03-Closed-Terms.tex) |
| IV | An Arithmetical Criterion for Rigidity in Compositional Truth | [PDF](04-Rigidity.pdf) · [TeX](04-Rigidity.tex) |
| V | Inductive Traces of Truth on Elementary End Extensions | [PDF](05-Inductive-Traces.pdf) · [TeX](05-Inductive-Traces.tex) |
| VI | Substitution and Disquotation over Elementary Arithmetic | [PDF](06-Substitution.pdf) · [TeX](06-Substitution.tex) |
| VII | Axiomatic Truth in Lean | [PDF](07-Truth-in-Lean.pdf) · [TeX](07-Truth-in-Lean.tex) |

From this directory, run `sha256sum -c SHA256SUMS` to verify the papers, sources, citations and supplements.

## Compilation

Each file contains its own preamble and bibliography. With a full TeX Live installation, run pdfLaTeX three times for the desired file. For example, from the directory containing the sources, use a fresh output directory.

```sh
mkdir -p build
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
    -output-directory=build 01-Uniform-Truth.tex || exit 1
done
```

There is no separate bibliography step. [CITATIONS.bib](CITATIONS.bib) is for readers citing the papers. Use the TeX for exact formulas, including overlines and subscripts that can be lost when copying PDF text.

## Additional proofs

[IV · Arithmetic consequences](04-Rigidity-Lean/README.md) and [VII · Preservation along chains](07-Truth-in-Lean-Lean/README.md) are checked separately. Each directory includes its own sources, prerequisites and `run.sh`. Both require the [pinned software checkout](https://github.com/CloudyParamecium0177/AxiomaticTruth/tree/ad6140882be91c3aa6c6eb2e1111b9c4554e0d18). The IV supplement needs the optional SingleTest module on Lean 4.24.0. VII uses the TruthLib reproduction build on Lean 4.36.0. Neither supplement forms part of the software build.

## Scope of the edition

Belle L. licenses the seven papers in PDF and LaTeX under the [Creative Commons Attribution 4.0 International licence (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/). When sharing a paper or an adaptation, credit Belle L., identify the paper and edition, link to the licence and indicate any changes.

The separate Lean proofs, shell scripts and accompanying documentation in `04-Rigidity-Lean/` and `07-Truth-in-Lean-Lean/` are licensed under the [Apache License, Version 2.0](LICENSE-APACHE-2.0).

These licences apply only to material the project has the right to license. Third-party works, including cited texts and software dependencies, retain their own terms. The software release *Axiomatic Truth in Lean* v0.1.1 is unchanged.
