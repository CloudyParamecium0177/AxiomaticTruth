# A guide to the 28 imports

[Overview](../README.md) · [Build](BUILD.md) · [Paper correspondence](PAPERS.md)

Read each first column as a complete Lean import, e.g.
`import TruthLib.Arithmetic.LocalCoding.Native`. The second column gives
a declaration to look up by its final name. The last column opens a small
client proof with the relevant namespaces already in scope. File names and
declaration namespaces need not agree. A dependency of one of these
modules is not automatically a supported entry point.

## Lean 4.36: arithmetic and elementary chains

| Import | Declaration and hypotheses | Client proof |
|---|---|---|
| `TruthLib.Arithmetic.LocalCoding.Native` | `coded_iff_native_induction`: for any external unary predicate on a PA model, local coding is equivalent to Foundation's bounded induction scheme. | [Unique bit tables](../clients/436/Examples/Native.lean) |
| `TruthLib.BoundedRelations` | `noUSB`: expansions of PA by bounded relations cannot define uniform satisfaction, even with parameters. Each symbol has its own bound; there are no new function symbols. | [Find an unbounded symbol](../clients/436/Examples/BoundedRelations.lean) |
| `TruthLib.PaperIClassification` | `allDEF_defineUTB_iff_cofinal`: strict cofinality of parameter-free definables characterizes the models in Paper I. | [Recover cofinality](../clients/436/Examples/PaperIClassification.lean) |
| `TruthLib.ModelTheory.EndChains` | `initial_iff`: in an elementary ω-chain all steps are initial iff each stage is initial in the direct limit. The language and bounding operators are arbitrary. | [A failed step](../clients/436/Examples/EndChains.lean) |

**Choosing a table.** `LocallyCoded T` says that for every internal
bound `b` some number agrees with `T` on indices below `b`. Its higher
bits are immaterial. `Table T b d` additionally requires `d < 2^b`;
this is why `table_unique` gives uniqueness. In
`native_arithmetic_localization` the arithmetic replacement formula is
chosen before the model, and the query bound before the predicate. The
formula tree is standard even when the parameter box and code are
nonstandard. This result uses PA.

## Lean 4.36: syntax, truth and satisfaction over EA

Here EA means IΔ₀ + Exp. The coding in [EAStrings](../../TruthLib/TruthLib/EAStrings.lean)
retains a leading 1, so the empty word has code 1 and zero digits are
not lost. Formula analysis, assignment restriction and substitution
operate on internal words. A free-variable condition of “at most x”
includes the vacuous case.

| Import | Declaration and hypotheses | Client proof |
|---|---|---|
| `TruthLib.EASyntax` | `close_oneFree`: close a formula using the literal name at the one possible free position. The proof respects shadowing. | [Independence of other names](../clients/436/Examples/EASyntax.lean) |
| `TruthLib.EASyntax.Local` | `denseClose_graph_local`, `nameClose_graph_local`: local bounded definability with a parsed input. These do not assert that both operations return the same word. | [Test a proposed output](../clients/436/Examples/Local.lean) |
| `TruthLib.EAFixedGraphDisquotation` | `code_disquotation_of_surjective`: term equations and six clauses suffice for a fixed standard template when an update ranges over all values at its slot and preserves the others. | [Compare two readings](../clients/436/Examples/EAFixedGraphDisquotation.lean) |
| `TruthLib.EATruth.Domain` | `canonical_iff_dense`, `unique_typed_extension`: characterize legal assignments and the unique typed representative of a canonical relation. | [When a dense relation descends](../clients/436/Examples/Domain.lean) |
| `TruthLib.EATruth.Transfer` | `rebaseTruth_CT`: one parameter-free definition per target witness convention works for either source. The predicate changes. | [Same reduct, different witnesses](../clients/436/Examples/Transfer.lean) |
| `TruthLib.EATruth.Comparison` | `via_numeral_closure`, `via_paper_satisfaction`: compare direct redefinition with the two different passages through a binary predicate. | [What typing adds](../clients/436/Examples/Comparison.lean) |
| `TruthLib.EATruth` | `truth_satisfaction`, `expansion_iff`: mutual definitions and existence of expansions on the same EA structure, for each witness convention. | [One table for both conventions](../clients/436/Examples/EATruth.lean) |

**Choosing a predicate.** In `RawCT b T`, `false` means successor
numerals and `true` means all literal closed terms. Both require typing.
`CanonicalCS D` imposes the six clauses only on legal formula-assignment
pairs. `TypedCanonicalCS D` also requires falsity elsewhere. For example,
given a typed solution D, changing D to true on every pair whose first
coordinate is zero preserves the clauses and both induced truth
predicates, but violates typing. Zero is not a formula word.

`RawCS R eval put` permits the witness type to differ from the value
type. Surjectivity lets one range over all values **after** disquoting a
standard template. It does not identify equal-valued terms as literal
words in every internal formula. If one starts with an arbitrary dense
relation rather than the reading of a canonical relation, one must also
check independence of slots outside the formula's free variables.

## Lean 4.36: internal PA proofs

All four imports below use **one modern coding**. The two PA presentations
differ at an arithmetic axiom. The finite list of added hypotheses is an
internal code `k`, not a Lean list of standard formulas.

| Import | Declaration and hypotheses | Client proof |
|---|---|---|
| `TruthLib.Checker.FiniteTransfer` | `of_base_simulation`, `same_list_derivable_iff`: transfer existence of a derivation under the same list, with the same end-sequent. | [Transfer nonderivability](../clients/436/Examples/FiniteTransfer.lean) |
| `TruthLib.Checker.Boundary` | `same_number_fails`: the same one-node derivation number need not pass both checkers. | [Refute pointwise inclusion](../clients/436/Examples/Boundary.lean) |
| `TruthLib.Checker.ReplaceVerify` | `verify`: given a checked replacement proof for one exceptional label and transfer of other legal leaves, IΣ₁ proves functionality and acceptance of the output. | [Unique output on standard inputs](../clients/436/Examples/ReplaceVerify.lean) |
| `TruthLib.Checker.ReplacePA` | `toModern_finite`, `toLegacy_finite`, `PA_toModern`, `PA_toLegacy`: specialize the program to PA in both directions. | [Round trip with unchanged conclusion](../clients/436/Examples/ReplacePA.lean) |

Use `TruthLib.Checker.Replace.translate` for the numerical operation
given an exceptional label, replacement proof and input code. The PA
specializations use fixed standard proof codes selected by
`Classical.choice`. Their primitive recursiveness and verification do not
give decimal values for those seeds or make the specialized definitions
computable by Lean's evaluator. See [compatibility](COMPATIBILITY.md).

## Lean 4.24: proof generation and the two witness conventions

| Import | Declaration and hypotheses | Client proof |
|---|---|---|
| `PropSnd.Hilbert.Generator` | `numeralProofGenerator`, `pa_acceptance`: one primitive recursive selector proof program, with PA verification on all legal internal inputs. | [Uniformity in the premises](../clients/424/Examples/Generator.lean) |
| `PropSnd.Hilbert.Rosser` | `pa_equivalence`, `pa_completeness`: compare the Hilbert calculi and internal truth-table validity. The comparison concerns proof existence. | [Apply modus ponens](../clients/424/Examples/Rosser.lean) |
| `PropSnd.Hilbert.TermTheories` | `theorem_4_1`, `theorem_4_1_nv`: with all closed terms, add the stated conjunction principle or its restricted regularity variant to propositional soundness. | [Compare the supplements](../clients/424/Examples/TermTheories.lean) |
| `PropSnd.Five.SatObject` | `theorem4_five`: interpret typed unary truth and binary satisfaction in each other in the five-connective presentation over PA. | [Transfer an arithmetic sentence](../clients/424/Examples/SatObject.lean) |
| `PropSnd.Five.CorollaryIII` | `closedTerm_CT0_proves_PA_consistency`: all closed-term witnesses, bounded truth induction and no REG assumption. | [Nonconservativity](../clients/424/Examples/CorollaryIII.lean) |
| `PropSnd.Witness.EraseVacuousArithmetic` | `arithmeticTransferTerm`: arithmetic transfer to nonvacuous closed-term truth with propositional soundness **and REG**. | [Contrapositive](../clients/424/Examples/EraseVacuousArithmetic.lean) |

## Lean 4.24: reflection and rigidity

| Import | Declaration and hypotheses | Client proof |
|---|---|---|
| `PropSnd.Reflection.OldProofRules` | `readout_progress_of_step`: a local soundness step for the ten sequent rules, relative to the logical laws and valid legal leaves. | [Find a failing predecessor](../clients/424/Examples/OldProofRules.lean) |
| `PropSnd.Reflection.OldProofTrace` | `guarded_strong_truth_trace`: PA, the Θ induction instance, a true seed, a Δ₁ test and a Σ₁-definable code function allow induction on accepted indices. | [Only the previous index](../clients/424/Examples/OldProofTrace.lean) |
| `PropSnd.Reflection.PAReadout` | `PA_global_reflection_old_codes`: every internal PA theorem reads true at every internal assignment under the original numeral CT₀ predicate. | [One bad assignment](../clients/424/Examples/PAReadout.lean) |
| `PropSnd.Reflection.PaperIIGlobalReflection` | `CT0_proves_PA_global_reflection`: the single object-language sentence for the old checker; `CSnd_proves_PA_consistency` uses the same proof predicate. | [Reflection and separation](../clients/424/Examples/PaperIIGlobalReflection.lean) |
| `PropSnd.NumeralRule.FinitePAReflection` | `finite_PA_reflection_of_legal`: arbitrary internal lists, with every legal extra axiom true at every assignment. | [Locate a false added premise](../clients/424/Examples/FinitePAReflection.lean) |
| `PropSnd.NumeralRule.FinitePAClosedReflection` | `finite_PA_closed_reflection`: for structurally closed added axioms, their zero-environment instances suffice. | [Closed conclusion at any assignment](../clients/424/Examples/FinitePAClosedReflection.lean) |
| `PropSnd.Rigidity.SingleTest` (optional) | `carrier_iff`, `counterexample_iff`: exact criteria for the specified family under standard non-hitting. | [Apply the criterion](../clients/424/Examples/SingleTest.lean) (needs the optional library source) |

**Why closedness matters.** An added open axiom `x = 0` is true at the
zero assignment. Universal introduction would give `∀ x, x = 0`. Thus
the zero-assignment test cannot replace the all-assignments premise for
arbitrary open axioms. In the closed case, `kernelCloseInstance_constant`
proves literal equality of decoded closures before any truth assumption.

The light source profile includes the single-test example for reading,
but not the optional library modules needed to build it. The single-test
entry imports neither concrete marker. To reproduce the
two chosen programs rather than apply the general result, use the
[rigidity guide](RIGIDITY.md).
