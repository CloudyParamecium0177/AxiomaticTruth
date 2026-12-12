import TruthLib.EAPaperReverseEndpoint
import TruthLib.EASyntax.Numeral

/-! All mathematical obligations of the actual numeral-truth-to-CS
closing operation, including the two-pass comparison at each binder. -/
namespace TruthLib.EAPaperNumeralClosureComplete
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open EAPaperLanguage EAPaperPredicateReadout EAPaperReverseEndpoint EAPaperNumeralSatisfaction
open EAClosingDenseConstructors EAPaperRawCT EACanonicalDenseRead

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem paperSatisfaction_of_compiledNumeral {T : V → Prop}
    (ct : RawCT false (numeralTruthGraphRead T)) :
    CanonicalCS (fun s a => paperSatisfactionFromTruth.Eval
      (s := paperStructure (fun v => T (v 0))) ![s,a] Empty.elim) :=
  paperSatisfaction_clauses ct exactNumeralLaws

end TruthLib.EAPaperNumeralClosureComplete
