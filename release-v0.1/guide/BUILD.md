# Building a selected part of the library

[Overview](../README.md) · [Imports](API.md) · [Papers](PAPERS.md)

Run shell examples from the directory containing `TruthLib/`,
`PropSnd_Lean4/` and `release-v0.1/`, unless the example changes directory.
Use a case-sensitive POSIX filesystem, Python 3.10 or later for the scripts,
Git and the matching Lean and Lake executables. With elan, each package's
`lean-toolchain` selects the version. On a first run allow for network
access, or supply the pinned tools and external packages locally.

## 1. Choose a package

| ID | Directory and Lake package | Lean | Upstream |
|---|---|---|---|
| 436 | [TruthLib](../../TruthLib/lakefile.toml), `TruthLib` | `leanprover/lean4:v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` | AlphaCentauri and Concatenation, with Foundation and mathlib inherited. [18 Git pins](../../TruthLib/lake-manifest.json). |
| 424 | [PropSnd_Lean4](../../PropSnd_Lean4/lakefile.toml), `propsnd` | `leanprover/lean4:v4.24.0`, commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` | [Foundation subset](../../PropSnd_Lean4/vendor/Foundation/SOURCE.md) by relative path, mathlib and other dependencies at [9 Git pins](../../PropSnd_Lean4/lake-manifest.json). |

Keep the two directories separate. Do not copy a `.lake` directory from
one to the other, put a prior build of this library on `LEAN_PATH`, or
run `lake update` to reproduce these versions. Resolved Git revisions,
not floating input branch names, determine the dependencies. See
[third-party sources](../THIRD_PARTY.md) for the main pins.

```sh
(cd TruthLib && lean --version && lake --version)
(cd PropSnd_Lean4 && lean --version && lake --version)
```

For a quick check, build one explicit module in the desired package:

```sh
(cd TruthLib && lake build +TruthLib.ModelTheory.EndChains:olean)
(cd PropSnd_Lean4 && lake build +PropSnd.Reflection.OldProofRules:olean)
```

Building a single module also builds its imports. `+Name:olean` asks
Lake for a Lean module, not a library with a similar name.

## 2. Choose the source profile

The source archive includes the full reproduction source set. The default
build profile is **Light**. It builds all ordinary public entries on the
chosen track; it does not build the optional rigidity entry or all paper
targets. Select a broader profile explicitly.

| Profile | 4.24 project modules | 4.36 project modules |
|---|---:|---:|
| `light` (default) | 174 | 177 |
| `public` (adds the optional 4.24 rigidity entry) | 704 | 177 |
| `reproduction` (all four paper checks supported) | 802 | 625 |

These are import closures, not counts of the entire archive. The archive
also contains eight additional 4.24 and one additional 4.36 compatibility
modules, so its two projects contain 810 and 626 local Lean modules,
respectively, plus 106 vendored 4.24 Foundation modules. A bare `lake build`
selects only a historical package target, not the Light or reproduction
profile. Before building, check the extracted package files:

```sh
sha256sum -c SHA256SUMS
python3 release-v0.1/check_scope.py . release-v0.1/candidate-scope.json --profile reproduction
```

## 3. Build the explicit roots

[build-targets.py](../build-targets.py) reads the
[scope manifest](../candidate-scope.json). Without `--lake` it prints one
import per line; with `--lake` it prints the corresponding Lake targets.
Use the source archive's build driver for the default Light profile:

```sh
python3 build.py 436
python3 build.py 424
# To build the complete reproduction target set on a track:
python3 build.py 436 --profile reproduction
python3 build.py 424 --profile reproduction
```

On a machine with limited memory, build the tracks one at a time and reduce
the number of Lean worker threads, for example:

```sh
LEAN_NUM_THREADS=2 python3 build.py 424
```

If preparing Git dependencies with shallow fetches, also fetch the
`v0.0.74` release tag for the locked 4.24 ProofWidgets commit. The 4.24
mathlib cache tool asks Lake to download ProofWidgets' official release,
and a checkout of the pinned commit alone may not contain the tag.

### Public upstream caches for 4.36

After Lake has materialized the locked packages, memory-constrained
installations can also use the official Formalized Formal Logic cache.
Run the following from `TruthLib/` using ordinary Git checkouts of the
resolved packages. This requests only the revision specified by the
unchanged lock (the checkout's `HEAD`), not an earlier cache revision.

```sh
export LAKE_CONFIG="$PWD/.lake/packages/Foundation/lake-cache.toml"
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
for pkg in Foundation AlphaCentauri Concatenation; do
  rev=$(git -C ".lake/packages/$pkg" rev-parse HEAD) || exit
  lake cache get --service=ffl --package="$pkg" \
    --repo="FormalizedFormalLogic/$pkg" --rev="$rev" --mappings-only || exit
done
python3 ../build.py 436
```

To prepare mathlib's official cache, run `lake exe cache get` from the
package directory; passing a list of mathlib module names limits the
download to their import closures. Lake matches the FFL cache entries
against build inputs and retrieves objects on demand. If a cache is
unavailable or does not match, Lake builds those modules from source.

The equivalent explicit Lake commands for Light are:

```sh
(set -e; cd TruthLib
 targets=$(python3 ../release-v0.1/build-targets.py 436 light --lake)
 test -n "$targets"
 lake build $targets)
(set -e; cd PropSnd_Lean4
 targets=$(python3 ../release-v0.1/build-targets.py 424 light --lake)
 test -n "$targets"
 lake build $targets)
```

In a POSIX shell the unquoted expansion is intentional: each generated
target is one argument. Substitute `public` to include the optional 4.24
module, or `reproduction` for the union with all paper roots. For just
the additional specialized entry, use:

```sh
(cd PropSnd_Lean4 && lake build +PropSnd.Rigidity.SingleTest:olean)
```

The [paper guide](PAPERS.md) and [rigidity guide](RIGIDITY.md) give
shorter selections and individual probe invocations. A module build does
not by itself run the probes.

## 4. Check independent use

The [examples](../clients/README.md) are path clients, each with its own manifest.
The [API guide](API.md) links each entry to its application. These
commands check the ordinary examples and migration tests; choose new
output paths each time:

```sh
checks=$(mktemp -d)
python3 release-v0.1/clients/verify.py 436 --build --out "$checks/436"
python3 release-v0.1/clients/verify.py 424 --build --out "$checks/424"
```

For the full 4.24 set, append `--optional` to the second invocation
and use a fresh output directory. Do not request it in a light tree.
The client builds test theorem applications in a downstream package, not
merely visibility of a declaration. They may reuse already built library
dependencies.

## 5. Start with no project artifacts

Use new output directories outside the checkout. Prepare the locked
external dependencies as described below **before** running the scripts.
These commands rebuild the selected project modules, not the Lean
toolchain. Prebuilt upstream artifacts, if used, remain trusted inputs;
a matching source revision is not a recompilation of those files.

```sh
fresh=$(mktemp -d)
python3 release-v0.1/replay/clean424.py --profile reproduction --out "$fresh/424"
python3 release-v0.1/replay/clean436.py --profile reproduction --out "$fresh/436"
```

- **4.24.** First prepare the external packages in
  `PropSnd_Lean4/.lake/packages` using the pinned manifest. For example,
  `(cd PropSnd_Lean4 && lake exe cache get)` requests mathlib's cache.
  If the required external artifacts are unavailable, build the needed
  external dependencies or use `--packages` with a prepared mirror.
  The script checks the nine packages' source and configuration digests,
  uses Lean to resolve imports, then invokes Lean directly. It rebuilds
  the imported vendored Foundation subset too. It treats project warnings
  as errors and keeps vendor diagnostics separate. The output includes
  `lib/lean/`, `lean-path.txt`, `plan.json`, `receipts.jsonl` and logs.
  The paper probes are separate; to check them against **these** outputs:

  ```sh
  (set -e; cd PropSnd_Lean4
   LEAN_PATH=$(cat "$fresh/424/lean-path.txt")
   export LEAN_PATH
   for p in ../release-v0.1/reproduction/424/*.lean; do
     lean -j1 -M4500 -DwarningAsError=true "$p"
   done)
  ```

- **4.36.** The script makes a fresh package, resolves pinned dependencies
  through Lake or checks a supplied `--packages` mirror of all 18 package
  trees, and builds the specified modules with stock Lake. A mirror
  needs the matching external artifacts for the no-build preflight.
  Use directories named for each package (including `doc-gen4` without
  quotation marks). Lake's rehash step can refresh hash metadata, so use
  a writable mirror. The script checks project import paths, compares the
  resulting module set with the profile and performs a no-build readback.
  The reproduction run also invokes the four 4.36 paper probes.
  Inspect `result.json`,
  `products.json`, `commands.json` and the logs, including diagnostics.
  Do not interpret normal Lake success as a warning-free strict build.

Both scripts accept `--jobs 1` for limited memory, `--plan-only` for
preflight without compilation and `--help` for tool and mirror options.
A plan is not a build result. The 4.24 and 4.36 scripts also accept
`light`, `public` and `compatibility` profiles. For the last one, only
the historical umbrella and its imports are selected.

## 6. Interpret the evidence

A project-source clean build starts with no objects produced by this project
or by the vendored 4.24 Foundation subset. If external caches are used,
record that separately from downloading the dependencies and from
compiling upstream sources. The [paper guide](PAPERS.md) gives the
strict Lean probe invocations. The probes check critical declarations
and expose some transitive assumptions; they do not replace a
proof-body audit or comparison to the mathematical statements.

The 4.24 clean replay uses Lean directly and fails on project warnings;
vendored diagnostics are kept separate. The 4.36 replay uses stock Lake.
Known 4.36 diagnostics in broader reproduction targets do not count as
a warnings-as-errors pass; do not suppress them to claim one.
