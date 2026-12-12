import TruthLib.EATruth
import TruthLib.EAPaperInterpretationEndpoint
import TruthLib.EAPaperNumeralClosureComplete

/-! Compatibility entry point. Both original typed formulas are recovered
from the public EA development. The two older imports keep their auxiliary
APIs visible to existing clients; neither is needed by TruthLib.EATruth. -/
namespace TruthLib.EAPaperTheorem4
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open EAPaperLanguage EAPaperRawCT

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem cs_defines_rawCT (closed : Bool) {D : V → V → Prop} (hD : TypedCanonicalCS D) :
    RawCT closed (fun s =>
      (paperTruthFromSatisfaction closed).Eval
        (s := paperStructure (fun v => D (v 0) (v 1))) ![s] Empty.elim) :=
  EATruth.cs_to_truth closed hD

theorem ct_defines_typedCS (closed : Bool) {T : V → Prop} (hT : RawCT closed T) :
    TypedCanonicalCS (fun s a =>
      paperSatisfactionFromTruth.Eval
        (s := paperStructure (fun v => T (v 0))) ![s,a] Empty.elim) :=
  EATruth.truth_to_cs closed hT

/-- Full EA version of the paper's theorem, for either witness convention.
Both displayed defining formulas are fixed and contain no parameters. -/
theorem theorem4_EA (closed : Bool) :
    (∀ D : V → V → Prop, TypedCanonicalCS D →
      RawCT closed (fun s =>
        (paperTruthFromSatisfaction closed).Eval
          (s := paperStructure (fun v => D (v 0) (v 1))) ![s] Empty.elim)) ∧
    (∀ T : V → Prop, RawCT closed T →
      TypedCanonicalCS (fun s a =>
        paperSatisfactionFromTruth.Eval
          (s := paperStructure (fun v => T (v 0))) ![s,a] Empty.elim)) :=
  EATruth.truth_satisfaction closed

end TruthLib.EAPaperTheorem4
