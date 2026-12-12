import PropSnd.NumeralRule.WitnessSignFrozen
import PropSnd.NumeralRule.WitnessVectorSignChoice

namespace PropSnd.NumeralRule.WitnessVectorBase
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessTable
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

open private all_matrix_only from PropSnd.NumeralRule.WitnessVectorDeduction in
/-- The logical loss of exactly one standard level, once the displayed
ordinary syntactic tuple certificates are available. No assumption about
standard length of the witness tuple is made. This does not construct
the three certificates for the matrix tuple compiler. -/
theorem tupleChoice_of_certificates (n : ℕ) (k b z out W : V)
    (hz : z < Exp.exp (b+1)) (hcan : ∀ i < b+1, ¬Sent i → i∉z)
    (hOut : Sent out) (hW : Sent (allQ 0 W))
    (hCons : let signed := π₁ (scanSteps k ⟪z,0⟫ (b+1))
      ¬ Level VBase (n+1) signed out)
    (hTerminal : let signed := π₁ (scanSteps k ⟪z,0⟫ (b+1))
      VBase signed (imp (allQ 0 (imp W out)) out))
    (hIll : let s := scanSteps k ⟪z,0⟫ (b+1)
      ∀ w, len w ≠ π₂ (π₂ s) →
        VBase (π₁ s) (imp (replace 0 (num w) W) out))
    (hTransfer : let s := scanSteps k ⟪z,0⟫ (b+1)
      ∀ w, len w = π₂ (π₂ s) →
        Level VBase n (updateP.eval ⟪k,⟪b,⟪z,w⟫⟫⟫) out →
        Level VBase n (concat (π₁ s) (replace 0 (num w) W)) out) :
    ∃ v, validP.eval ⟪k,⟪b,v⟫⟫ = 1 ∧
      ∀ i : ℕ, i ≤ n → ¬ Level VBase i (updateP.eval ⟪k,⟪b,v⟫⟫) out := by
  let s := scanSteps k ⟪z,0⟫ (b+1)
  have hex : ∃ w, len w = π₂ (π₂ s) ∧
      ¬ Level VBase n (updateP.eval ⟪k,⟪b,⟪z,w⟫⟫⟫) out := by
    by_contra H
    apply hCons
    refine Or.inr ⟨hOut,imp W out,?_,?_,hTerminal⟩
    · apply sent_all
      intro x r hx
      rw [sub_imp,all_matrix_only hW x r hx,hOut x r]
    · intro w
      rw [sub_imp,hOut]
      by_cases he : len w = π₂ (π₂ s)
      · have Hbad : Level VBase n (updateP.eval ⟪k,⟪b,⟪z,w⟫⟫⟫) out := by
          by_contra hh
          exact H ⟨w,he,hh⟩
        exact (vector_level_deduction n (sentInstance hW w) hOut).mp (hTransfer w he Hbad)
      · exact level_mono _ (Nat.zero_le n)
          (⟨sentImp _ _ (sentInstance hW w) hOut,hIll w he⟩ :
            Level VBase 0 (π₁ s) (imp (replace 0 (num w) W) out))
  obtain ⟨w,hw,h⟩ := hex
  exact ⟨⟪z,w⟫,signed_tuple_valid hz hcan hw,
    fun i hi hbad => h (level_mono _ hi hbad)⟩

end
end PropSnd.NumeralRule.WitnessVectorBase
