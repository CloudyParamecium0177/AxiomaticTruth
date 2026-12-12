import PropSnd.NumeralRule.CountableCofinalTruth
import PropSnd.Hilbert.Standard

/-! The cofinal table construction yields an actual CT0 expansion of the
same arithmetic domain from the stated standard-level initial consistency.
Regularity and the particular initial tagged model are separate endpoints. -/
namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.Arithmetic.Object
open PropSnd.Hilbert.Object
open PropSnd.Hilbert.Standard (satisfies_clauseSentence)
open PropSnd.NumeralRule.WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem actual_CT0_of_clauses_and_codes {S : V → Prop} (cl : Clauses S)
    (typed : ∀ p, S p → Sent p)
    (tabs : ∀ B : V, ∃ v, ∀ e ≤ B, S e ↔ nth v e = 1) :
    (expanded S).toStruc ⊧* CT0 := by
  letI expV := expanded S
  haveI : Structure.Eq L V := ⟨fun _ _ => Iff.rfl⟩
  change V ⊧ₘ* CT0
  apply ModelsTheory.add_iff.mpr
  constructor
  · apply ModelsTheory.add_iff.mpr
    constructor
    · apply ModelsTheory.add_iff.mpr
      refine ⟨ModelsTheory.add_iff.mpr ⟨inferInstance,?_⟩,?_⟩
      · exact Theory.modelsTheory_onTheory₁.mpr (inferInstanceAs (V ⊧ₘ* 𝗣𝗔))
      · exact modelsTheory_iff.mpr fun hσ => by
          rw [Set.mem_singleton_iff.mp hσ]
          exact satisfies_clauseSentence cl
    · exact modelsTheory_iff.mpr fun hσ => by
        rw [Set.mem_singleton_iff.mp hσ]
        exact (models_typing S).mpr typed
  · apply modelsTheory_iff.mpr
    rintro _ ⟨⟨n,p⟩,rfl⟩
    exact PositiveHistory.raw_induction_of_bounded_entries tabs p

theorem cofinalModel_CT0 {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    (big out k₀ : V) (hbig : CountableWitness.Nonstandard big) (hout : Sent out)
    (hk₀ : ∀ i < len k₀, Sent (nth k₀ i))
    (h₀ : ∀ j : ℕ, ¬ Level VBase j k₀ out)
    (bounds : ℕ → V) (hcof : ∀ b, ∃ n, b ≤ bounds n) :
    ∃ S : V → Prop, (expanded S).toStruc ⊧* CT0 ∧
      ∀ p, hasEntry k₀ p → S p := by
  obtain ⟨S,hS,ht,_,_,hc,hK,_,_⟩ :=
    cofinalTruth_clauses_actual cl ind big out k₀ hbig hout hk₀ h₀ bounds hcof
  exact ⟨S,actual_CT0_of_clauses_and_codes hS ht hc,hK⟩

/-- On a countable arithmetic model the external enumeration supplies
the cofinal bounds. No recursive saturation hypothesis is used. -/
theorem countableModel_CT0 [Countable V] {T : V → Prop}
    (cl : Clauses T) (ind : ThetaInduction T)
    (big out k₀ : V) (hbig : CountableWitness.Nonstandard big) (hout : Sent out)
    (hk₀ : ∀ i < len k₀, Sent (nth k₀ i))
    (h₀ : ∀ j : ℕ, ¬ Level VBase j k₀ out) :
    ∃ S : V → Prop, (expanded S).toStruc ⊧* CT0 ∧
      ∀ p, hasEntry k₀ p → S p := by
  obtain ⟨bounds,hbounds⟩ := exists_surjective_nat V
  exact cofinalModel_CT0 cl ind big out k₀ hbig hout hk₀ h₀ bounds
    (fun b => by obtain ⟨i,hi⟩ := hbounds b; exact ⟨i,hi.ge⟩)

end PropSnd.NumeralRule.WitnessTable
