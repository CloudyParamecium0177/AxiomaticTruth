# What can be transported?

[Overview](../README.md) · [API](API.md) · [Changes](../CHANGELOG.md)

The two packages address overlapping mathematical questions. They use
different versions of Lean, different revisions of Foundation and, in
some arguments, different arithmetic grammars. Neither package consumes
the other package's compiled modules. There is no intended combined
`import`.

## Six checks for a proposed reuse

| If you need… | What to establish | Available example |
|---|---|---|
| A fixed standard formula | Agreement of evaluations, including the parameter assignment. | `code_disquotation_of_surjective` uses external induction with arbitrary internal assignments. |
| Internal syntax | Legality, substitution, scoping, and literal output equality where required. | `close_oneFree` and `denseClose_oneFree` treat one possible free variable, even when absent. |
| Existence of a proof | Derivability of the corresponding end-sequent, with the specified hypotheses. | `same_list_derivable_iff` preserves the extra-axiom list and sequent on modern codes. |
| A particular proof-producing function | A standard program plus verification that the target checker accepts its actual output. | `Replace.verify` and the two PA specializations. |
| Truth or satisfaction | The intended clauses, domain restrictions, witness convention and identity of the predicate under discussion. | `rebaseTruth_CT` changes the predicate; `PA_global_reflection_old_codes` reads the original one. |
| Arithmetic consequences | A translation that preserves the arithmetic sentences in question, in each needed direction. | `corollary_five` permits independent REG choices, without equating the two expansions. |

The entries solve different problems. In particular, an existence proof
for a new derivation does not compute it, and agreement at standard codes
does not give agreement at arbitrary internal codes.

### Which PA checker?

The [4.36 replacement theorem](../../TruthLib/TruthLib/Checker/ReplacePA.lean)
compares `TruthLib.Checker.Legacy.pa` and the modern native PA on the
**same 4.36 syntax**. For x < y the legacy axiom asks for z with
x + z = y. The modern axiom also requires z < y + 1. A one-node proof for
the unbounded version is rejected by the other checker
(`same_number_fails`). The translator substitutes a checked proof
and weakens to the required sequent
(`gap_repaired`). The proof number can change. The end-sequent and the
internal additional-axiom list do not.

The three-input numerical function takes a label, a proof of that label
and a derivation number. Its arithmetic graph is total and single-valued
on all inputs. Preservation requires an accepted input derivation and
the hypotheses of `verify`. The specialized proofs use two fixed
standard seed codes, not a fresh choice inside each model. This proves
primitive recursiveness, not availability of the two chosen seeds as
evaluated numerals. The verification sentence quantifies over the
internal list and derivation number. IΣ₁ proves it, hence PA does too.

This does not transport arbitrary 4.24 proof numbers to 4.36 or justify
substituting a modern regular-truth argument for Paper II's old no-REG
proof. In particular, `Tower.NativeCT0.reflects` and
`OldKernel.PA_global_reflection_old_codes` have different hypotheses,
readings and checkers.

### Which truth predicate?

Write Rᵦ(T) for direct transfer to witness convention b, C(T) for closing
by numerals, S(T) for the binary interpretation used in Paper III, and
Pᵦ(D) for the truth predicate defined from binary satisfaction. The
[comparison](../../TruthLib/TruthLib/EATruth/Comparison.lean) gives the
following pointwise equivalences on **all** inputs:

- Pᵦ(C(T)) ↔ Rᵦ(T), by `via_numeral_closure`.
- Pᵦ(S(T)) ↔ Rᵦ(Rₙᵤₘ(T)), by `via_paper_satisfaction`.

Here Rₙᵤₘ is `rebaseTruth false`. The second identity has an extra
numeral normalization because S uses it before closing. These are
equivalences of evaluations, not literal identities of formula codes.
They do not say that the composite returns T. A proof that a particular
binary predicate satisfies the clauses is a separate assertion.

### Which notion of closed term?

In the modern PA development, `ClosedTerms e` uses
`IsSemitermVec ℒₒᵣ (len e) 0 e`: no unbound de Bruijn slots, but free
names may remain. `Tower.ClosedList e` requires actual closed terms.
`ClosedList.vector` yields the former condition **and** shift invariance.
Neither label is the EA parser's closed-word predicate. Consult the
definition used in the theorem before applying a substitution lemma.

## Questions not settled in v0.1.1

- For typed CT⁻ with **all closed-term** witnesses, PropSnd alone, no
  REG and no truth induction, the present proofs decide neither arithmetic
  conservativity over PA nor PropRef for the original predicate. These
  are distinct questions. Paper III assumes bounded truth induction for
  its consistency corollary.
- Global reflection for PA, reflection for PA with an internally finite
  table of true additional axioms, and the full arithmetic strength of a
  truth theory are separate claims. The [tower argument](RIGIDITY.md)
  supplies the stated upper bound for its own class of models.
- The rigidity counterexample concerns the displayed hypotheses on ρ.
  It supplies neither a classification of arbitrary code transformations
  nor a solution for every stronger admissibility condition.
- There is no general conversion theorem identifying the internal
  syntaxes, proof objects, truth predicates and ranks of both Lean
  packages. A shared name, similar formulation or matching standard
  instance cannot serve as such a theorem.
