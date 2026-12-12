import PropSnd.NumeralRule.WitnessVectorJointLogic
import PropSnd.NumeralRule.FinitePremiseClosed
import PropSnd.NumeralRule.FinitePAProofEmpty

namespace PropSnd.NumeralRule.WitnessVectorBase
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.NamedEncode PropSnd.NumeralRule.FoundationFreeNames
open scoped LO.FirstOrder.Arithmetic
noncomputable section
local instance witnessVectorConsequenceDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1400000

open private proof_verum from PropSnd.NumeralRule.FinitePremiseReverse in
theorem native_consequence_conjunction (K J : V)
    (h : ∀ i < lh J, IsFormula ℒₒᵣ (znth J i) ∧ FinitePAProof.Provable K (znth J i)) :
    ∀ i ≤ lh J, FinitePAProof.Provable K (FinitePAProof.conjunction J i) := by
  apply paInd
  · arith_def
  · intro _
    rw [FinitePAProof.conjunction_zero]
    exact ⟨_,proof_verum K⟩
  · intro i ih hi
    have hlt := lt_of_lt_of_le (lt_add_one i) hi
    obtain ⟨hp,⟨d,hd⟩⟩ := h i hlt
    obtain ⟨s,hs⟩ := ih hlt.le
    rw [FinitePAProof.conjunction_succ]
    exact ⟨_,FinitePAProof.conjProofCode_ok hp
      (FinitePAProof.conjunction_formula J (fun j hj => (h j hj).1) _ hlt.le) hd hs⟩

theorem native_consequence_transfer {K J p : V}
    (hJ : FinitePAProof.ClosedAxiomList J) (hp : ClosedFormula p)
    (h : ∀ i < lh J, FinitePAProof.Provable K (znth J i)) :
    FinitePAProof.Provable J p → FinitePAProof.Provable K p := by
  intro H
  have hc := FinitePAProof.conjunction_formula J (fun i hi => (hJ.2 i hi).1) _ le_rfl
  have h1 := (FinitePAProof.finite_deduction_closed hJ hp).mp H
  obtain ⟨d,hd⟩ := (FinitePAProof.provable_empty _).mpr h1
  have hdK : FinitePAProof.Proof K d (qqOr (neg ℒₒᵣ (FinitePAProof.fullConjunction J)) p) :=
    ⟨hd.1,FinitePAProof.derivation_extend (fun _ hf => False.elim (FinitePAProof.not_listed_empty _ hf)) hd.2⟩
  obtain ⟨s,hs⟩ := native_consequence_conjunction K J (fun i hi => ⟨(hJ.2 i hi).1,h i hi⟩) _ le_rfl
  exact ⟨_,FinitePAProof.mpProofCode_ok hc hp.1 hdK hs⟩

private theorem named_closed {p : V} (h : Sent p) : ClosedFormula (encodeFormula p) :=
  (closedFormula_iff_shift).mpr ⟨(encode_signed p).1,encodeFormula_closed_shift h⟩

theorem vector_consequence_transfer {k j p : V} (hp : Sent p)
    (h : ∀ i < len j, Sent (nth j i) ∧ VBase k (nth j i)) :
    VBase j p → VBase k p := by
  rw [vector_base_iff,vector_base_iff]
  let S := vectorToSeq j
  have hlen : lh (encodePremises S) = len j :=
    (encodePremises_exact S).2.1.trans (vectorToSeq_spec j).2.1
  have hix (i : V) (hi : i < lh (encodePremises S)) :
      znth (encodePremises S) i = encodeFormula (nth j i) := by
    have hi' : i < len j := hlen ▸ hi
    rw [(encodePremises_exact S).2.2 i ((vectorToSeq_spec j).2.1.symm ▸ hi'),
      (vectorToSeq_spec j).2.2 i hi']
  apply native_consequence_transfer
  · exact ⟨(encodePremises_exact S).1,fun i hi => (hix i hi).symm ▸ named_closed (h i (hlen ▸ hi)).1⟩
  · exact named_closed hp
  · intro i hi
    rw [hix i hi]
    exact (vector_base_iff _ _).mp (h i (hlen ▸ hi)).2

theorem vector_consequence_transfer_level {k j p : V} (n : ℕ)
    (h : ∀ i < len j, Sent (nth j i) ∧ VBase k (nth j i)) :
    Level VBase n j p → Level VBase n k p := by
  induction n generalizing p with
  | zero => exact fun H => ⟨H.1,vector_consequence_transfer H.1 h H.2⟩
  | succ n ih =>
    rintro (H | ⟨hp,m,hm,hI,hBase⟩)
    · exact Or.inl (ih H)
    · exact Or.inr ⟨hp,m,hm,fun a => ih (hI a),
        vector_consequence_transfer (sentImp _ _ hm hp) h hBase⟩

end
end PropSnd.NumeralRule.WitnessVectorBase
