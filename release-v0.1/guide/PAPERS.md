# Reproducing the four papers

[Overview](../README.md) · [Build profiles](BUILD.md) · [Rigidity](RIGIDITY.md)

Use the **reproduction** source profile for this guide. The ordinary
public imports cover only part of this material. The titles and section
numbers refer to the four manuscripts. Their natural-language texts are
distributed separately and are not included in this source archive.

The following shell commands start at the directory containing both Lean
packages. They select modules, then run the corresponding checks. Each
subshell stops at the first failure. A probe may inspect more than the
headline theorem, or only selected declarations. For the larger dependency
audit see [Build and replay](BUILD.md).

## I. Definable Elements and Uniform Truth

For a model M of PA, DEF⁻ specifies D at the codes of **standard**
arithmetic formulas with at most one designated variable free. D picks
out the unique solution if there is one, and nothing otherwise. The
scheme leaves nonstandard codes unconstrained. UTB⁻ asks for uniform
biconditionals for standard formulas and all internal arguments. The
4.36 encoding iterates the literal term context `t + 1`, starting at 0;
its first positive numeral is the compound term `0 + 1`.

Theorem 1 characterizes the models in which **every** DEF⁻ expansion
defines such a truth predicate with finitely many parameters: for each
a in M, some parameter-free definable b satisfies a < b. The positive
direction uses a single parameter-free definition. If cofinality fails,
the minimal D already gives a counterexample, even with parameters. Its
graph is then bounded in both coordinates. The key obstruction is
`BoundedRelations.noUSB`, which rules out defining uniform satisfaction
in a bounded relational expansion. The conversion
`definesUSB_iff_definesUTB` retains the same parameter assignment.

| Where to look | What to inspect |
|---|---|
| 4.36, [PaperIClassification](../../TruthLib/TruthLib/PaperIClassification.lean) | `TruthLib.DefinableElements.allDEF_defineUTB_iff_cofinal`, `existsDEF_noUTB` and `cofinal_defines_UTB` use the same modern arithmetic syntax. |
| 4.36, `TruthLib.PaperINonprime` and `TruthLib.PaperIConversionTyping` | The §4 example `exists_nonprime_model_allDEF_defineUTB` and the §5 domain and parameter checks `toUnary_typed`, `legal_sentence_iff_has_presentation`, `fromUnary_USB`. |
| 4.24, `PropSnd.Definability.CanonicalUTBClassification` | `PropSnd.Definability.allDEF_defineUTB_iff_cofinal` is an independent proof with its own code convention. |

```sh
(set -e; cd TruthLib
 lake build +TruthLib.PaperIClassification:olean
 lake env lean -j1 -M4500 -DwarningAsError=true ../release-v0.1/reproduction/436/AuditPaperIComplete.lean)
(cd release-v0.1/clients/436 && lake build +Examples.PaperIClassification:olean)
(set -e; cd PropSnd_Lean4
 lake build +PropSnd.Definability.CanonicalUTBClassification:olean
 lake env lean -j1 -M4500 -DwarningAsError=true ../release-v0.1/reproduction/424/AuditPaperIMain.lean)
```

The modern probe named `AuditPaperIComplete` predates the modern
classification. It covers the nonprime example and conversion modules.
The separate [classification client](../clients/436/Examples/PaperIClassification.lean)
actually uses the modern biconditional. No comparison here identifies
nonstandard formula codes across the two packages.

## II. Propositional Soundness and Bounded Truth Induction

Reference text: the full manuscript, not the abbreviated
core proof. The formalization uses the paper's permitted primitive
¬, ∧, ∀ grammar. PropSnd has **empty** propositional premises; PropRef
allows an internally finite list of true premises. Both concern internal
proofs, including nonstandard ones.

```sh
(set -e; cd PropSnd_Lean4
 lake build +PropSnd.PaperII:olean
 lake env lean -j1 -M4500 -DwarningAsError=true ../release-v0.1/reproduction/424/AuditPaperII.lean)
```

- **Theorem 1.** In `PropSnd.Hilbert.Object`, `CSnd_equiv_CInd`
  gives induction for the restriction `Sent(e) ∧ T(e)` when typing is
  absent. With typing, `CTSnd_equiv_CT0` gives bounded induction for T
  itself. `CSndNV_equiv_CIndNV` and `CTSndNV_equiv_CT0NV` restrict the
  quantifier clauses on both sides to nonvacuous instances. These
  equivalences use successor numerals and no REG.
- **§§2–3 and Appendix B.** `Generator.pa_acceptance` verifies the
  selector proof program in PA. `exactDisjunctionH` supplies an outer
  disjunction whose truth is equivalent to truth of some list entry. It
  need not be the ordinary left-associated disjunction.
  `Rosser.pa_equivalence` and `Rosser.pa_completeness` compare proof
  systems and internal assignments. Repeated letters in the Boolean
  skeleton are identified by literal code identity.
- **Reflection and consistency.** `BPRef_equiv_BInd` concerns
  propositional reflection on the typed Boolean base. Separately, under
  `PropSnd.Reflection.OldKernel`, `PA_global_reflection_old_codes`
  reads an actual PA proof at any assignment; `CT0_proves_PA_global_reflection`
  proves one sentence using the zero-environment closure.
  `CSnd_proves_PA_consistency` and
  `CSnd_not_arithmetically_conservative` concern the untyped, full
  numeral theory. The PA checker is the one used for incompleteness.
- **§4.** For typed truth with all closed terms, `theorem_4_1` gives
  equivalence to CT₀ for the **same predicate** after adding one of two
  supplements to PropSnd. The first requires truth of the specified
  nonempty conjunctions of true equations with a common right-hand term.
  The second requires invariance of these conjunctions under equal-valued
  replacements. `theorem_4_1_nv` is the nonvacuous version. Neither
  result drops the supplement.
- **§5.** `context_original_assignment_equivalence` requires PA proofs
  of total choice, endpoint separation and uniqueness at the chosen
  values. `horner_assignment_equivalence` works at each standard radix
  k > 1 on all internal inputs and retains literal zero digits.
  `AutomatonNumerals.designated_orbit` requires the specified coding,
  return-word, iteration, injectivity and designation laws. A finite
  automaton argument alone does not supply them.
- **Changes of witnesses.** `witness_classes` transports arithmetic
  consequences by changing the predicate. In contrast,
  `CTtermPSProg_equiv_CTtermPSRef` concerns the original predicate:
  over typed closed-term truth plus PropSnd, the stated progression
  regularity condition and PropRef are equivalent. The proof uses two
  blocks of rows instead of the manuscript's interleaving.
- **Appendix A.** Vacuity erasure transfers arithmetic consequences.
  `arithmeticTransferTerm` still requires REG in the nonvacuous
  closed-term source. The transfer does not attribute full reflection to
  its original predicate. The counterexample in
  `PropSnd.Witness.EraseVacuousCountermodel` rejects the PA theorem
  “∃x, 0 = 0” on the standard natural numbers despite satisfying both
  nonvacuous presentations, typing, REG, PropSnd and bounded induction.

## III. Compositional Truth with Closed-Term Witnesses

Here the arithmetic language is 0, S, +, ×, =, with ¬, ∧, ∨, ∃, ∀ as
logical primitives. Quantifier clauses include vacuous binders. The two
witness classes are literal successor numerals and all internally coded
closed terms.

```sh
(set -e; cd PropSnd_Lean4
 lake build +PropSnd.Five.CorollaryIII:olean +PropSnd.Five.SatObject:olean
 lake env lean -j1 -M4500 -DwarningAsError=true ../release-v0.1/reproduction/424/AuditPaperIIIFinalPA.lean)
(set -e; cd TruthLib
 lake build +TruthLib.EAPaperTheorem4:olean
 lake env lean -j1 -M4500 -DwarningAsError=true ../release-v0.1/reproduction/436/AuditPaperIIIFinalEA.lean)
```

1. **Theorem 1 over PA.** `PropSnd.Five.theorem1_five` interprets
   either choice of witness class in either source. The parameter-free
   definitions `P5B` and `P5Bstar` inherit bounded induction when it is
   present. The second gives simultaneous REG for the **new** predicate
   without requiring it for the source.
2. **Corollary 3.** `corollary_five` equates the arithmetic consequences
   of the two CT₀ theories, with REG chosen independently on each side.
   `closedTerm_CT0_proves_PA_consistency` uses Paper II's exact PA proof
   predicate. The [closed-term conclusion](../../PropSnd_Lean4/PropSnd/Five/CorollaryIII.lean)
   assumes bounded truth induction. Replacing it by PropSnd is precisely
   the step that these results do not supply.
3. **Theorem 4.** `PropSnd.Five.theorem4_five` gives both interpretations
   over PA as translations of actual derivability statements.
   `D5form` defines satisfaction from truth; `P5form` defines truth
   from satisfaction. Over EA, `TruthLib.EATruth.truth_satisfaction`
   provides `paperSatisfactionFromTruth` and `paperTruthFromSatisfaction`
   in every model on the same arithmetic structure.
   `TruthLib.EAPaperTheorem4.theorem4_EA` recovers the paper entry.
   The binary predicate is false outside legal pairs. A legal assignment
   lists exactly the free-variable values in increasing index order.
   Substitution and closing commute as **codes** under the indicated
   hypotheses. Neither REG nor induction on truth or satisfaction is a
   premise. The EA result is a uniform interpretation in models, not
   a direct translation of derivability or an internal proof-code map.
   The optional additive numerals and the 0, 1, +, ×; ¬, ∨, ∃ encoding
   at the end of the manuscript are outside this verification.

## IV. An Idempotent Counterexample to Rigidity in CT₀

The [rigidity guide](RIGIDITY.md) gives the two reproduction commands,
the fixed-program quantifiers and the exact status of the cross-version
argument. For the main existential statement, begin with
`PropSnd.NumeralRule.NativeExistential.idempotent_counterexample`.
For the manuscript's Aω test one must also inspect the separate source
theorem and the conditional result for that particular program.
