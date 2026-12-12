import TruthLib.EATruth.Canonical
import TruthLib.EATruth.NumeralGraph
import TruthLib.EAPaperPredicateReadout

/-! The original single formula factors extensionally through two fixed
formulas. This is an equality of model-level readings, on *all* inputs;
it never identifies the two object-language codes. -/
namespace TruthLib.EATruth
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open EAPaperLanguage EAPaperPredicateReadout EAPaperReverseEndpoint

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem satisfaction_compose (T : V → Prop) (s a : V) :
    paperSatisfactionFromTruth.Eval (s := paperStructure (fun v => T (v 0))) ![s,a] Empty.elim ↔
    (closeWith numeralOfTruth).Eval (s := paperStructure (fun v => T (v 0))) ![s,a] Empty.elim := by
  rw [paperSatisfaction_readout,closeWith_graph]
  simp_rw [numeralOfTruth_eval]
  constructor
  · rintro ⟨c,f,z,hc,hf,hpos,hj,ht⟩
    exact ⟨c,hc,f,z,hf,hpos,hj,ht⟩
  · rintro ⟨c,hc,f,z,hf,hpos,hj,ht⟩
    exact ⟨c,f,z,hc,hf,hpos,hj,ht⟩

end TruthLib.EATruth
