# Axiomatic Truth

Seven mathematical papers by **Belle L.** and the Lean library *Axiomatic Truth in Lean* study truth and satisfaction over arithmetic, including models with nonstandard formulas and proofs.

**[Read the papers](PAPERS.md)** · **[Find a result](RESULTS.md)** · **[Build the library](release-v0.1/guide/BUILD.md)**

| For readers looking for | Start here |
| --- | --- |
| Papers I–VII, PDFs, LaTeX, theorem locations and citations | [Papers · `papers-v1.0.0`](PAPERS.md) |
| Statements, exact hypotheses and formal counterparts | [Mathematical results](RESULTS.md) |
| Lean modules, definitions and examples | [API guide](release-v0.1/guide/API.md) and [software overview](release-v0.1/README.md) |
| What the library proves and what the paper supplements add | [Formalization coverage](COVERAGE.md) and [supplements](PAPERS.md#supplements) |
| Human and AI work, priority, academic exchanges and verification | [Contributions and verification](CONTRIBUTIONS.md) |

## Two of the results

Over PA with typed compositional truth and successor-numeral witnesses, propositional soundness is equivalent to bounded truth induction. Neither direction assumes regularity. With all closed terms as witnesses, [two questions remain open](RESULTS.md#open-1-4).

A primitive recursive idempotent fixes all standard codes and preserves every regular numeral CT₀ expansion, yet changes truth at a sentence in a countable model. [Paper IV](papers/04-Rigidity.pdf) gives an arithmetic criterion for the single-test family.

## Axiomatic Truth in Lean · software v0.1.1

The [software tag](https://github.com/CloudyParamecium0177/AxiomaticTruth/tree/ad6140882be91c3aa6c6eb2e1111b9c4554e0d18) and the paper edition are versioned separately. With the pinned tools and dependencies installed, run either command from the repository root.

```sh
python3 build.py 436
python3 build.py 424
```

The first builds TruthLib with Lean 4.36, the second PropSnd with Lean 4.24. Both default to **Light**. The [original four-paper guide](release-v0.1/guide/PAPERS.md) describes the larger Reproduction profile of v0.1.1. Papers IV and VII also have [separate Lean proofs](PAPERS.md#supplements). See [formalization.yaml](formalization.yaml) for the original software distribution.

## Research standards

The project follows Belle L.’s [*Research Standards in Mathematical Logic and Philosophy*](https://github.com/CloudyParamecium0177/ResearchStandards/blob/36a0db3811ad602cc98a6c60be574255527b67d1/README.md) (13 December 2026), a separate handbook. The [account of their use](CONTRIBUTIONS.md#research-and-review-standards) explains the mathematical and editorial review of this edition and the role of Glazer’s protocols.

## Attribution, citation and licensing

Maintained by Belle L. AI systems made substantial contributions to the research and, in several cases, decisive ones. Use [CITATION.cff](CITATION.cff) for the software and the [individual citations](papers/CITATIONS.bib) for the papers. Paper VII and the software share a title.

[Apache-2.0](LICENSE) covers the original software and technical documentation as specified in [NOTICE](NOTICE). See also [upstream sources](release-v0.1/THIRD_PARTY.md). The papers and their LaTeX sources are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean supplements and their scripts use Apache-2.0. See the [scope of these licences](papers/README.md#scope-of-the-edition).
