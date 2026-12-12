# Axiomatic Truth in Lean

**Version 0.1.0.** The original software and technical documentation are
licensed under [Apache-2.0](../LICENSE). See the [third-party notices](THIRD_PARTY.md)
for the terms and sources of upstream materials.

This library studies truth and satisfaction over models of arithmetic,
including models with nonstandard sentence codes and proof lengths. Its
two Lean packages are independent. Choose a package by the theorem you
need, then import the corresponding module.

| Question | Start here |
|---|---|
| When does bounded induction for an arbitrary predicate give a code for each bounded initial segment? | [Local coding](../TruthLib/TruthLib/Arithmetic/LocalCoding/Native.lean), Lean 4.36 |
| Which PA models admit uniform truth in every expansion by a predicate for unique definitions? | [Classification](../TruthLib/TruthLib/PaperIClassification.lean), 4.36 |
| How do truth and satisfaction define one another over elementary arithmetic? | [Truth and satisfaction](../TruthLib/TruthLib/EATruth.lean), 4.36 |
| How do I convert an internal derivation between two PA presentations with the same extra axioms? | [Proof conversion](../TruthLib/TruthLib/Checker/ReplacePA.lean), 4.36 |
| Does numeral truth with propositional soundness prove Con(PA) without regularity? | [Reflection and consistency](../PropSnd_Lean4/PropSnd/Reflection/PaperIIGlobalReflection.lean), 4.24 |
| What changes for closed-term witnesses? | [Paper II versus Paper III](guide/PAPERS.md), 4.24 and 4.36 |
| Can a primitive recursive idempotent preserve CT₀ yet change a truth value? | [The two rigidity constructions](guide/RIGIDITY.md); the closed existential theorem uses 4.24 alone |

## First proof

Start at the directory containing `TruthLib/`, `PropSnd_Lean4/` and
`release-v0.1/`. With the pinned Lean tools and dependencies available,
run either command in a shell:

```sh
(cd release-v0.1/clients/436 && lake build +Examples.Native:olean)
(cd release-v0.1/clients/424 && lake build +Examples.OldProofRules:olean)
```

The [first client](clients/436/Examples/Native.lean) derives a **unique**
bounded bit table from induction for an arbitrary external predicate. The
[second](clients/424/Examples/OldProofRules.lean) uses the rule laws
and validity of axiom leaves to show that a failing sequent forces
another failure at a smaller accepted index. Neither proof requires the
optional rigidity import. See the [client instructions](clients/README.md)
for using the library in a separate project.

## Where to go next

- [Build and replay](guide/BUILD.md): toolchains, dependency locks, profile
  sizes, import targets, checks and their limits.
- [API guide](guide/API.md): all 28 entry modules, with a declaration and a
  worked application for each. [Machine-readable roots](public-roots.json).
- [Paper-by-paper guide](guide/PAPERS.md): theorem names, hypotheses,
  alternate arguments and commands for the reproduction profile.
- [Compatibility and open questions](guide/COMPATIBILITY.md): what the
  translations preserve and which claims remain outside their scope.
- [Changes](CHANGELOG.md) and [credits](THIRD_PARTY.md).

The default build driver is **Light**. This archive also contains the
full Lean reproduction scope, including the optional `SingleTest` entry
and both rigidity proof routes. It does not contain the manuscripts.
The [source inventory](candidate-scope.json) records the package file
hashes and distinguishes ordinary entries from paper-only targets.
