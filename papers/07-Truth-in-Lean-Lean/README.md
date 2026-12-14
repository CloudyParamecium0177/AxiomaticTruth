# Axiomatic Truth in Lean — Supplement to Section 4

The files accompany the manuscript by Belle L. They are separate from [Axiomatic Truth v0.1.1](https://github.com/CloudyParamecium0177/AxiomaticTruth/tree/ad6140882be91c3aa6c6eb2e1111b9c4554e0d18). Use Lean 4.36.0 with the dependencies locked in that checkout.

## Running the checks

From the root of a clean checkout of v0.1.1, with the pinned toolchain available, prepare the dependencies.

```sh
sha256sum -c SHA256SUMS
python3 build.py 436 --profile reproduction
```

In this supplement run the following command, giving the path to the repository root.

```sh
sh run.sh /path/to/AxiomaticTruth
```

The script compiles source copies in a fresh temporary directory with warnings treated as errors and reports statements and transitive axioms. It builds each imported supplement module before checking the next one. It never adds a file to the checkout. An imported library and the Lean kernel form part of the trust boundary.

## Mathematical scope

| Source | What is proved |
| --- | --- |
| SegmentCover.lean | For abstract segments and codes satisfying the stated finite-set and reflection conditions, the criterion for preservation for every predicate, and a separate criterion for one predicate. |
| InductionUnion.lean | Both criteria on actual PA models and elementary embeddings, using the native bounded induction scheme. The chain has external index type ℕ. |
| BooleanTruth.lean | An arithmetic recursion with the stated syntactic equations tests an entire truth table at an internal length. Every old table persists and bounded induction holds in the union. |
| NativeBoolean.lean | An implementation of the recursion for internal arithmetic sentences in negation normal form. The assumed truth clauses are typing, truth of verum, complement under duality, and conjunction. |
| BoundedElementarity.lean | Given persistent tables, arithmetic elementarity entails bounded elementarity for the expanded predicate. The last theorem supplies the tables from the preceding concrete Boolean construction. |

The main entry points are `InductionUnion.preservation_iff`, `InductionUnion.stable_iff`, `BooleanTruth.Native.persistence`, `BooleanTruth.Native.induction_union` and `BooleanTruth.Native.bounded_elementary`. The last three require no end-extension hypothesis. The models may have arbitrary cardinality within the indicated Lean universe.

The statements about the cardinality of the sparse traces, eventual equality of normalized codes, the bounded-parameter-box corollary, general directed unions, and the converse with arbitrary values on nonsentences have paper proofs. The code gives no counterexample to the compositional theory with all closed terms and propositional soundness.
