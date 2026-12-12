import PropSnd.NumeralRule.CountableCofinalModel
import PropSnd.NumeralRule.NativeTermComputation

namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.Arithmetic.Object
open PropSnd.Hilbert.Object
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne

/-- The identical predicate is regular: both literal implications have
actual internally checked PA proofs, even for nonstandard list length. -/
theorem ordinaryImpClosed_reg {S : V → Prop} (hc : OrdinaryImpClosed S) :
    Simul.Reg S := by
  intro f xs ts ts' hd _ _ ha hts hts'
  obtain ⟨hm,hn⟩ := NativeTermComputation.native_named_simul_REG f xs ts ts' hd ha
  refine ⟨hc _ _ hts' ?_,hc _ _ hts ?_⟩ <;>
    rw [encode_imp,(encode_signed _).2.2]
  · exact hm
  · exact hn

/-- An ordinary-implication regularity proof can be used at the actual
cofinal union, without altering any decisions in that union. -/
theorem cofinalModel_CT0REG_with
    (makeReg : ∀ {S : V → Prop}, OrdinaryImpClosed S →
      (∀ B : V, ∃ v, ∀ e ≤ B, S e ↔ nth v e = 1) → Simul.Reg S)
    {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    (big out k₀ : V) (hbig : CountableWitness.Nonstandard big) (hout : Sent out)
    (hk₀ : ∀ i < len k₀, Sent (nth k₀ i))
    (h₀ : ∀ j : ℕ, ¬ Level VBase j k₀ out)
    (bounds : ℕ → V) (hcof : ∀ b, ∃ n, b ≤ bounds n) :
    ∃ S : V → Prop, (expanded S).toStruc ⊧* (CT0 + {regSentence}) ∧
      ∀ p, hasEntry k₀ p → S p := by
  obtain ⟨S,hS,ht,_,himp,hc,hK,_,_⟩ :=
    cofinalTruth_clauses_actual cl ind big out k₀ hbig hout hk₀ h₀ bounds hcof
  letI expV := expanded S
  haveI : Structure.Eq L V := ⟨fun _ _ => Iff.rfl⟩
  refine ⟨S, ModelsTheory.add_iff.mpr
    ⟨actual_CT0_of_clauses_and_codes hS ht hc,?_⟩,hK⟩
  exact modelsTheory_iff.mpr fun hσ => by
    rw [Set.mem_singleton_iff.mp hσ]
    exact models_regSentence.mpr (makeReg himp hc)

theorem cofinalModel_CT0REG {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    (big out k₀ : V) (hbig : CountableWitness.Nonstandard big) (hout : Sent out)
    (hk₀ : ∀ i < len k₀, Sent (nth k₀ i))
    (h₀ : ∀ j : ℕ, ¬ Level VBase j k₀ out)
    (bounds : ℕ → V) (hcof : ∀ b, ∃ n, b ≤ bounds n) :
    ∃ S : V → Prop, (expanded S).toStruc ⊧* (CT0 + {regSentence}) ∧
      ∀ p, hasEntry k₀ p → S p :=
  cofinalModel_CT0REG_with (fun himp _ => ordinaryImpClosed_reg himp)
    cl ind big out k₀ hbig hout hk₀ h₀ bounds hcof

theorem countableModel_CT0REG [Countable V] {T : V → Prop}
    (cl : Clauses T) (ind : ThetaInduction T)
    (big out k₀ : V) (hbig : CountableWitness.Nonstandard big) (hout : Sent out)
    (hk₀ : ∀ i < len k₀, Sent (nth k₀ i))
    (h₀ : ∀ j : ℕ, ¬ Level VBase j k₀ out) :
    ∃ S : V → Prop, (expanded S).toStruc ⊧* (CT0 + {regSentence}) ∧
      ∀ p, hasEntry k₀ p → S p := by
  obtain ⟨bounds,hbounds⟩ := exists_surjective_nat V
  exact cofinalModel_CT0REG cl ind big out k₀ hbig hout hk₀ h₀ bounds
    (fun b => by obtain ⟨i,hi⟩ := hbounds b; exact ⟨i,hi.ge⟩)

#print axioms ordinaryImpClosed_reg
#print axioms cofinalModel_CT0REG
#print axioms countableModel_CT0REG

end PropSnd.NumeralRule.WitnessTable
