# Foundation source subset

Upstream: [FormalizedFormalLogic/Foundation at `f830b90e00de1777125bd78d3f60a5ddfe247b70`](https://github.com/FormalizedFormalLogic/Foundation/tree/f830b90e00de1777125bd78d3f60a5ddfe247b70).

The 106 Lean files under `Foundation/` and the [Apache 2.0 license](LICENSE)
match the files at the corresponding upstream paths byte for byte. This is
a subset of Foundation, not a checkout of the whole repository. It includes
the proof checker and incompleteness dependencies as well as arithmetic and
syntax. The earlier provenance note incorrectly lists 72
Lean files for this snapshot.

The [Lake configuration](lakefile.toml) is local. Unlike the upstream
release-candidate toolchain, the parent package uses
[Lean 4.24.0](../../lean-toolchain) and mathlib v4.24.0
(`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`). The [parent manifest](../../lake-manifest.json)
records the path dependency and pins all Git dependencies. Build this
subset from the parent package. It is distinct from the Foundation revision
used by the Lean 4.36 package.
