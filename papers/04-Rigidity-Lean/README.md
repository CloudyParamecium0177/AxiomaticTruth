# Arithmetic consequences of the single-test criterion

This independent supplement proves the four assertions of Corollary 6 of *An Arithmetical Criterion for Rigidity in Compositional Truth* for the program and coding of [Axiomatic Truth in Lean v0.1.1](https://github.com/CloudyParamecium0177/AxiomaticTruth/tree/ad6140882be91c3aa6c6eb2e1111b9c4554e0d18). The two Lean files are additions to the paper. The tagged project is unchanged.

## Reproduction

Use a case-sensitive POSIX filesystem, Git and elan. In a new directory, set `supp` to the absolute path of this supplement and run

```sh
supp=/absolute/path/to/supplement
git clone --depth 1 --branch v0.1.1 https://github.com/CloudyParamecium0177/AxiomaticTruth.git
cd AxiomaticTruth
test "$(git rev-parse HEAD)" = ad6140882be91c3aa6c6eb2e1111b9c4554e0d18
unset LEAN_PATH
(cd PropSnd_Lean4 && lake build +PropSnd.Rigidity.SingleTest:olean)
sh "$supp/run.sh" "$PWD"
```

The first build needs the pinned dependencies, including the vendored Foundation subset. Follow the project's [build guide](https://github.com/CloudyParamecium0177/AxiomaticTruth/blob/ad6140882be91c3aa6c6eb2e1111b9c4554e0d18/release-v0.1/guide/BUILD.md) for dependency and cache options. Keep the original Lake manifest. A default package build omits the required optional module.

For a checkout with that module already built, run just `sh run.sh /path/to/AxiomaticTruth` from this directory. The script checks the pinned compiler, obtains the package search path from Lake, and builds both files in a fresh temporary directory with warnings treated as errors. There is no generated source or dependency on the 4.36 package. The checker prints the result, the definition of arithmetic extension, the field types, and the axioms of the proof. It fails if an axiom outside `propext`, `Classical.choice`, and `Quot.sound` occurs there.

## Statement

The only project import in `RigidityConsequences.lean` is `PropSnd.Rigidity.SingleTest`. The theorem `RigidityConsequences.corollary_six` takes a program, a proof that no input in the external natural numbers returns 1, and a Boolean selecting the optional sentence-domain axiom. Write E for the selected theory, R for its rigidity sentence for the given transformation, and N for the lifting of the arithmetic no-hit sentence.

| Projection of Results | Assertion |
|---|---|
| extensions | For every set Γ of arithmetic sentences, E plus the lift of Γ proves R if and only if it proves N. |
| positive | E plus R and E have the same arithmetic consequences. |
| negative | E plus ¬R and E plus ¬N have the same arithmetic consequences. |
| internal | E proves the sentence R ↔ N if and only if E proves N. |

Only the last projection puts a biconditional inside the proof sign. The set Γ need not be computably enumerable. When an argument needs a separating predicate, it passes to a countable countermodel and applies `carrier_iff` on its arithmetic reduct. To enforce rigidity, it uses the image predicate and idempotence. The private hypotheses used to organize these deductions are discharged in the final theorem. This proof uses the 4.24 coding throughout. The paper gives a separate proof and does not require identification of different Gödel numberings.
