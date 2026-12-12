import PropSnd.NumeralRule.WitnessVectorBase

namespace PropSnd.NumeralRule.WitnessVectorBase
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.NamedEncode
open scoped LO.FirstOrder.Arithmetic
noncomputable section
local instance : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def VBase (k w : V) : Prop := Semiformula.Evalbm V ![k,w] vectorNamedProvability

theorem vector_base_iff (k w : V) :
    VBase k w ↔ FinitePAProof.Provable (encodePremises (vectorToSeq k)) (encodeFormula w) :=
  vectorNamedProvability_exact ![k,w]

theorem vector_base_deduction {k v w : V} (hv : Sent v) :
    VBase (concat k v) w ↔ VBase k (imp v w) := by
  rw [vector_base_iff,vector_base_iff,vectorToSeq_append]
  exact namedBaseDeduction_model _ _ _ (vectorToSeq_spec _).1 (encodeFormula_closed_shift hv)

theorem vector_base_succ_forward {k v m w : V} (hv : Sent v) :
    VBase (concat k v) (imp (allQ 0 m) w) →
    VBase k (imp (allQ 0 (imp v m)) (imp v w)) := by
  rw [vector_base_iff,vector_base_iff,vectorToSeq_append]
  exact terminal_named_base_transform (vectorToSeq_spec _).1 hv

theorem vector_base_succ_reverse {k v m w : V} :
    VBase k (imp (allQ 0 m) (imp v w)) →
    VBase (concat k v) (imp (allQ 0 m) w) := by
  rw [vector_base_iff,vector_base_iff,vectorToSeq_append]
  exact terminal_named_base_reverse (vectorToSeq_spec _).1

open private listed_append from PropSnd.NumeralRule.SingleDeductionExactPR in
theorem vector_base_append_mono (k v w : V) : VBase k w → VBase (concat k v) w := by
  rw [vector_base_iff,vector_base_iff,vectorToSeq_append,
    encodePremises_append (vectorToSeq_spec k).1]
  rintro ⟨d,hd⟩
  exact ⟨d,hd.1,FinitePAProof.derivation_extend (fun _ => listed_append (encodePremises_exact _).1) hd.2⟩

theorem vector_level_append_mono (n : ℕ) (k v w : V) :
    Level VBase n k w → Level VBase n (concat k v) w := by
  induction n generalizing k w with
  | zero => exact fun h => ⟨h.1,vector_base_append_mono _ _ _ h.2⟩
  | succ n ih =>
    rintro (H | ⟨hw,m,hm,hI,hB⟩)
    · exact Or.inl (ih _ _ H)
    · exact Or.inr ⟨hw,m,hm,fun a => ih _ _ (hI a),vector_base_append_mono _ _ _ hB⟩

private theorem all_matrix_only {x m : V} (h : Sent (allQ x m)) : Only x m := by
  intro y r hn
  have H := h y r
  rw [sub_allQ,if_neg (Ne.symm hn)] at H
  exact (PropSnd.Hilbert.allQ_inj H).2

theorem vector_level_sent (n : ℕ) (k w : V) : Level VBase n k w → Sent w := by
  induction n with
  | zero => exact And.left
  | succ n ih => exact fun h => h.elim ih And.left

/-- Exact (ded) at each external standard index, on the very lists
emitted by the witness-table program. The terminal premise is the actual
verified native PA derivation transformation in both directions. -/
theorem vector_level_deduction (n : ℕ) {k v w : V} (hv : Sent v) (hw : Sent w) :
    Level VBase n (concat k v) w ↔ Level VBase n k (imp v w) := by
  induction n generalizing k v w with
  | zero =>
    change (Sent w ∧ VBase (concat k v) w) ↔ (Sent (imp v w) ∧ VBase k (imp v w))
    rw [vector_base_deduction hv]
    exact ⟨fun h => ⟨sentImp _ _ hv hw,h.2⟩,fun h => ⟨hw,h.2⟩⟩
  | succ n ih =>
    constructor
    · intro H
      change Level VBase n (concat k v) w ∨ _ at H
      rcases H with H | ⟨_,m,hm,hI,hB⟩
      · exact Or.inl ((ih hv hw).mp H)
      · refine Or.inr ⟨sentImp _ _ hv hw,imp v m,?_ ,?_,vector_base_succ_forward hv hB⟩
        · apply sent_all
          intro x r hx
          rw [sub_imp,hv x r,all_matrix_only hm x r hx]
        · intro a
          rw [sub_imp,hv]
          exact (ih hv (sentInstance hm a)).mp (hI a)
    · intro H
      change Level VBase n k (imp v w) ∨ _ at H
      rcases H with H | ⟨_,m,hm,hI,hB⟩
      · exact Or.inl ((ih hv hw).mpr H)
      · refine Or.inr ⟨hw,m,hm,?_,vector_base_succ_reverse hB⟩
        intro a
        exact vector_level_append_mono n k v _ (hI a)

end
end PropSnd.NumeralRule.WitnessVectorBase
