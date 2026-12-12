import TruthLib.EAPaperPredicateReadout
import TruthLib.EAPaperTransferGuarded

/-! Transport exact compositional clauses along pointwise equality of the
object-language readout, with arithmetic domain and operations unchanged. -/
namespace TruthLib.EAPaperInterpretationEndpoint
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open EAPaperLanguage EAPaperPredicateReadout EAPaperTransferRoot
open EAPaperRawCT EACanonicalDenseRead EAPaperTransferGuarded

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem guardedCT_congr {closed : Bool} {T P : V → Prop}
    (h : ∀ s, T s ↔ P s) (ht : GuardedCT closed T) : GuardedCT closed P := by
  have he : T = P := funext (fun s => propext (h s))
  exact he ▸ ht

theorem canonicalCS_congr {D Q : V → V → Prop}
    (h : ∀ s a, D s a ↔ Q s a) (hd : CanonicalCS D) : CanonicalCS Q := by
  have he : D = Q := funext (fun s => funext (fun a => propext (h s a)))
  exact he ▸ hd

/-- This equates the clauses for the constructed arithmetic graph with the
clauses about the actual parameter-free formula in the paper vocabulary. -/
theorem paperTruth_clauses {closed : Bool} {D : V → V → Prop}
    (hD : GuardedCT closed (compiledTruth D closed)) :
    GuardedCT closed (fun s =>
      (paperTruthFromSatisfaction closed).Eval
        (s := paperStructure (fun v => D (v 0) (v 1))) ![s] Empty.elim) :=
  guardedCT_congr (fun s => (paperTruth_readout D closed s).symm) hD

/-- The satisfaction-to-truth half over EA, with no REG, for both
the numeral and all-literal-closed-term target conventions. -/
theorem CS_defines_CT_EA (D : V → V → Prop) (hD : CanonicalCS D) (closed : Bool) :
    GuardedCT closed (fun s =>
      (paperTruthFromSatisfaction closed).Eval
        (s := paperStructure (fun v => D (v 0) (v 1))) ![s] Empty.elim) :=
  paperTruth_clauses (compiledTruth_guardedCT hD closed)

end TruthLib.EAPaperInterpretationEndpoint
