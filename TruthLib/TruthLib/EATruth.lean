import TruthLib.EATruth.Composition
import TruthLib.EATruth.Transfer

/-! Truth and satisfaction on the *same* EA-model. Each direction has
one fixed parameter-free formula. This is mutual definability of models
of the indicated theories, not a recovery law for their source predicates
and not a map between internal proof codes. -/
namespace TruthLib.EATruth
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
export EAPaperLanguage (paperTruthFromSatisfaction paperSatisfactionFromTruth paperStructure)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- Recover the paper's original formula, not just a new equivalent
presentation on legal inputs. The factorization also covers illegal pairs. -/
theorem truth_to_cs (closed : Bool) {T : V → Prop} (ct : RawCT closed T) :
    TypedCanonicalCS (fun s a =>
      paperSatisfactionFromTruth.Eval
        (s := paperStructure (fun v => T (v 0))) ![s,a] Empty.elim) := by
  have he := funext (fun s => funext (fun a => propext (satisfaction_compose T s a)))
  rw [he]
  exact closeWith_CS (fun v => T (v 0)) numeralOfTruth (numeralOfTruth_CT closed ct)

/-- Paper III, Theorem 4 over IΔ₀ + Exp, for literal numeral (false)
or arbitrary literal closed-term (true) witnesses. -/
theorem truth_satisfaction (closed : Bool) :
    (∀ D : V → V → Prop, TypedCanonicalCS D →
      RawCT closed (fun s =>
        (paperTruthFromSatisfaction closed).Eval
          (s := paperStructure (fun v => D (v 0) (v 1))) ![s] Empty.elim)) ∧
    (∀ T : V → Prop, RawCT closed T →
      TypedCanonicalCS (fun s a =>
        paperSatisfactionFromTruth.Eval
          (s := paperStructure (fun v => T (v 0))) ![s,a] Empty.elim)) :=
  ⟨fun _ => cs_to_truth closed, fun _ => truth_to_cs closed⟩

/-- No passage to an elementary extension, choice of extra arithmetic
parameters, or change of the underlying arithmetic operations. -/
theorem expansion_iff (closed : Bool) :
    (∃ T : V → Prop, RawCT closed T) ↔ ∃ D : V → V → Prop, TypedCanonicalCS D := by
  constructor
  · rintro ⟨T,ct⟩; exact ⟨_, truth_to_cs closed ct⟩
  · rintro ⟨D,cs⟩; exact ⟨_, cs_to_truth closed cs⟩

end TruthLib.EATruth
