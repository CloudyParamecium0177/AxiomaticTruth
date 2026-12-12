import TruthLib.EATruth.Clauses
import TruthLib.EAPaperPredicateReadout
import TruthLib.EAPaperRawQuantifier

/-! Canonical binary satisfaction yields truth for either literal
witness convention. The code-level transfer is shared with the
normalization of an arbitrary source CT predicate. -/
namespace TruthLib.EATruth
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open EAPaperLanguage EAPaperPredicateReadout EAPaperTransferRoot
open EAPaperRawCT EAPaperTransferGuarded EAPaperRawConstructorCuts

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem rawCT_of_compiler {closed : Bool} {D : V → V → Prop} {P : V → Prop}
    (resolve : ∀ s, P s ↔ compiledTruth D closed s)
    (ct : GuardedCT closed (compiledTruth D closed)) : RawCT closed P := by
  rw [show P = compiledTruth D closed from funext (fun s => propext (resolve s))]
  exact EAPaperRawConstructorCuts.GuardedCT.toRawCT ct

/-- The arity-two source is read on the one-element *canonical assignment*
of the compiled word. The target accepts precisely the stipulated witnesses. -/
theorem canonical_to_truth (closed : Bool) {D : V → V → Prop} (hD : EACanonicalDenseRead.CanonicalCS D) :
    RawCT closed (fun s =>
      (paperTruthFromSatisfaction closed).Eval
        (s := paperStructure (fun v => D (v 0) (v 1))) ![s] Empty.elim) :=
  rawCT_of_compiler (paperTruth_readout D closed) (compiledTruth_guardedCT hD closed)

/-- The typed source of the paper is a special case. No change of
formula or of the resulting predicate is made here. -/
theorem cs_to_truth (closed : Bool) {D : V → V → Prop} (hD : TypedCanonicalCS D) :
    RawCT closed (fun s =>
      (paperTruthFromSatisfaction closed).Eval
        (s := paperStructure (fun v => D (v 0) (v 1))) ![s] Empty.elim) :=
  canonical_to_truth closed hD.clauses

end TruthLib.EATruth
