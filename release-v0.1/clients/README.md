# Using the library from another Lake project

These two projects are examples of downstream code. Each requires **one**
local library package. Each file in `Examples/` imports **one** library
module and proves an application of its statements. There is no project
source pasted into the example, no import of the research checkout, and no
shared Lean environment between the two versions.

| Directory | Library path, relative to that directory | Default examples | Separate target |
|---|---|---:|---|
| [436](436/lakefile.toml) | `../../../TruthLib` | 15 | `Checks` |
| [424](424/lakefile.toml) | `../../../PropSnd_Lean4` | 12 | `Checks`, `Specialized` (one more example) |

## First run

From this directory, use the pinned Lean toolchain for each example.
With elan installed, changing directory selects the appropriate toolchain.
The relative paths assume that `release-v0.1/` sits beside the two packages.

```sh
(cd 436 && lake build +Examples.Native:olean)
(cd 424 && lake build +Examples.OldProofRules:olean)
```

The [first example](436/Examples/Native.lean) derives uniqueness of an
initial-segment bit table from bounded induction in an expansion by an
arbitrary unary predicate. The [second](424/Examples/OldProofRules.lean)
uses one local soundness step contrapositively to locate a failing earlier
node and an assignment. It does **not** assume induction on an arbitrary
external relation.

In either directory, `lake build` builds the `Examples` library. In
`424/` only, `lake build Specialized` selects
[SingleTest](424/Examples/SingleTest.lean). The latter needs the public
profile with the optional closure present, or the reproduction profile.
The [entry list](entries.json) records the 28 imports and 32 application
theorems. The [API guide](../guide/API.md) explains their hypotheses.

For a new project, copy one directory, edit the `path` of its sole
`[[require]]`, and adjust the corresponding path in `lake-manifest.json`.
For 4.24, also adjust the inherited `Foundation` path to the new library's
`vendor/Foundation` directory. Do not replace it with the 4.36 upstream.
Keep the Git revisions pinned. Starting with an empty project cache may
require downloading the locked dependencies.

## Independent checks

`verify.py` requires Python 3.10 or newer. Give it a new output directory.
The following commands build the required targets and then check each file
in its own Lean process:

```sh
python3 verify.py 436 --build --out /tmp/truth-436-check
python3 verify.py 424 --build --optional --out /tmp/truth-424-check
```

Omit `--optional` on 4.24 to leave out `SingleTest`. Omit `--build` only
if the library dependencies in that **consumer** workspace are already
built. The script removes inherited Lean import paths, starts `lake env`,
checks the resolved library and vendored dependency, and uses `lean --deps`
to identify the exact direct import for each example. It treats warnings
during client elaboration as errors and checks the printed transitive
axioms of each named application against `propext`, `Classical.choice` and
`Quot.sound`. These are checks on client proofs, not a substitute for an
audit of every declaration inside the library.

`summary.json` records each result, including the hash of the imported
`.olean` **in that run**. A different platform or build can legitimately
change this hash. The example source hashes in `entries.json` pin the
unmodified examples; copy an example under a new name to experiment.
If you supply a local Lake packages override, you need to verify its
upstream trees independently. An override is not a fresh network install.

## Adapting existing proofs

### Lean 4.24: the eight logical laws and the axiom case

`RuleReadout R A` now extends `LogicalReadout R`. Given a record `laws`
of the eight logical laws and an axiom proof `ha`, use
`RuleReadout.mk laws ha`, or `{ toLogicalReadout := laws, axiomTrue := ha }`.
For `h : RuleReadout R A`, `h.verum` and `h.axiomTrue` work. When writing
the parent projection explicitly, use `LogicalReadout.verum h.toLogicalReadout`.
The old nine positional arguments, the former fully qualified logical
projections, and the old recursor pattern are not a source-compatible API.
[OldFields](424/Checks/OldFields.lean) proves equivalence with the original
nine-field proposition in both directions.

If a proof uses object-theoretic reflection rather than the finite-list
lemma, import `PropSnd.Reflection.PaperIIGlobalReflection` directly. Do
not rely on an earlier transitive import through `FinitePAReflection`.

### Lean 4.36: a witness need not be a value

The expression `RawCS R eval put` still has three explicit arguments.
For `put : Env → V → W → Env`, the additional implicit `W` is inferred.
Use `RawCS (W := V) R eval put` for value updates. Code spelling out
`@RawCS`, its constructor, projections, or recursor must account for the
new implicit argument. [OriginalCS](436/Checks/OriginalCS.lean) recovers
the original six field types and disquotation statements. It does not
identify two literal names that happen to denote the same value.

### Lean 4.36: what can be executed?

[Program](436/Checks/Program.lean) separates three claims:

1. `Legacy.toModern` and `Legacy.toLegacy` are fixed unary functions on
   natural numbers. Both satisfy `Primrec`. Theorems verify the output
   against the corresponding target checker, retaining the same end-sequent
   and the same internal extra-axiom list.
2. `Replace.translate g q d` runs for explicitly supplied natural numbers:
   the exceptional label, its replacement proof number, and the input
   number. Evaluating it with `(g,q,d) = (0,2,8101)` and `(1,2,8101)`
   yields `1937` and `8101`. These are deliberately raw inputs testing the
   two sides of the label comparison. No derivability is asserted for
   `q = 2`. Sound conversion requires the checked seed and the other
   hypotheses of `Replace.verify`.
3. The specializations choose fixed standard proof codes using
   `Classical.choice`. Their correctness is proved; their concrete numeric
   values have not been supplied as executable constants. This is not a
   ready-to-run unary converter. Both presentations here use the same
   **4.36** internal coding; no conversion of arbitrary 4.24 numbers is
   claimed.

Checks are separate from the 28 entry examples. Build them with
`lake build Checks` in the corresponding project.
