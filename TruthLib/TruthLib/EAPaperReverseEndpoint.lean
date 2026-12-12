import TruthLib.EATruth.Composition

/-! Align the two code-level stages of the reverse definition with its
single, exact-language binary formula. -/
namespace TruthLib.EAPaperReverseEndpoint
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open EAPaperLanguage EAPaperPredicateReadout EAPaperDefinitionFormulas
open EAPaperNumeralSatisfaction
open EAPaperRawCT EACanonicalDenseRead

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem paperSatisfaction_eq_twoStages (T : V → Prop) (s a : V) :
    paperSatisfactionFromTruth.Eval (s := paperStructure (fun v => T (v 0))) ![s,a] Empty.elim ↔
      sat (numeralTruthGraphRead T) s a := by
  rw [EATruth.satisfaction_compose,EATruth.closeWith_eval]
  simp_rw [EATruth.numeralOfTruth_eval]

theorem paperSatisfaction_clauses {T : V → Prop}
    (ct : RawCT false (numeralTruthGraphRead T)) (codes : NumeralCloseLaws V) :
    CanonicalCS (fun s a => paperSatisfactionFromTruth.Eval
      (s := paperStructure (fun v => T (v 0))) ![s,a] Empty.elim) := by
  have h := numeralCT_defines_canonicalCS ct codes
  have he : sat (numeralTruthGraphRead T) = (fun s a => paperSatisfactionFromTruth.Eval
      (s := paperStructure (fun v => T (v 0))) ![s,a] Empty.elim) :=
    funext (fun s => funext (fun a => propext (paperSatisfaction_eq_twoStages T s a).symm))
  exact he ▸ h

end TruthLib.EAPaperReverseEndpoint
