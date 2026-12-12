import PropSnd.NumeralRule.HistoryTableReadout
import PropSnd.NumeralRule.WitnessVectorDeduction
import PropSnd.NumeralRule.FinitePremiseReverse

namespace PropSnd.NumeralRule.WitnessVectorBase
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.NamedEncode PropSnd.NumeralRule.WitnessTable
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem proof_nativeOr {K p q d : V}
    (hp : IsFormula ℒₒᵣ p) (hq : IsFormula ℒₒᵣ q)
    (h : FinitePAProof.Proof K d p) :
    FinitePAProof.Provable K (p ^⋎ q) := by
  let s : V := {p ^⋎ q}
  let r := insert p (insert q s)
  let d' := wkRule r d
  have hw : FinitePAProof.Derivation K d' := by
    apply (FinitePAProof.derivation_cases _ _).mpr
    refine ⟨?_,?_⟩
    · simp [d',r,s,hp,hq]
    · right; right; right; right; right; right; left
      refine ⟨r,d,rfl,?_ ,h.2⟩
      rw [h.1]
      intro x hx
      simp at hx
      simp [r,hx]
  refine ⟨orIntro s p q d',by simp [s],(FinitePAProof.derivation_cases _ _).mpr ?_⟩
  refine ⟨by simp [s,hp,hq],?_⟩
  right; right; right; left
  exact ⟨s,p,q,d',rfl,by simp [s],by simp [d',r],hw⟩

private theorem listed_from_hasEntry {k a : V} (h : hasEntry k a) :
    FinitePAProof.Listed (encodePremises (vectorToSeq k)) (encodeFormula a) := by
  obtain ⟨i,hi,eq⟩ := h
  rw [listed_encodePremises]
  refine ⟨i, ?_, ?_⟩
  · simpa [(vectorToSeq_spec k).2.1] using hi
  · rw [(vectorToSeq_spec k).2.2 i hi,eq]

/-- In the actual native vector-based base proof predicate, contrary
entries prove any target, including at nonstandard sentence codes. -/
theorem vector_base_of_encoded_conflict {k a b w : V}
    (p : hasEntry k a) (n : hasEntry k b)
    (eq : encodeFormula b = Bootstrapping.neg ℒₒᵣ (encodeFormula a)) : VBase k w := by
  rw [vector_base_iff]
  let K := encodePremises (vectorToSeq k)
  let P := encodeFormula a
  let W := encodeFormula w
  have hp : IsFormula ℒₒᵣ P := (encode_signed a).1
  have hw : IsFormula ℒₒᵣ W := (encode_signed w).1
  have nn := listed_from_hasEntry n
  rw [eq] at nn
  have d := FinitePAProof.proof_listed hp (listed_from_hasEntry p)
  have e := FinitePAProof.proof_listed (by simpa using hp : IsFormula ℒₒᵣ (Bootstrapping.neg ℒₒᵣ P)) nn
  obtain ⟨i,hi⟩ := proof_nativeOr (by simpa using hp : IsFormula ℒₒᵣ (Bootstrapping.neg ℒₒᵣ P)) hw e
  exact ⟨_,FinitePAProof.mpProofCode_ok hp hw hi d⟩

/-- Specialization to the literal old complementary entry. -/
theorem vector_base_of_complementary_entries {k a w : V}
    (p : hasEntry k a) (n : hasEntry k (Code.neg a)) : VBase k w := by
  apply vector_base_of_encoded_conflict p n
  exact (show encodeFormula (Code.neg a) = encodeComplement a from by
    simp [encodeFormula,encodeComplement,formulaPair_neg]).trans (encode_signed a).2.2

/-- Actual ordinary proof-theoretic inconsistency, stated directly on native checked conclusions. -/
theorem vector_base_of_opposite_proofs {k a w : V}
    (p : VBase k a) (n : VBase k (Code.neg a)) : VBase k w := by
  rw [vector_base_iff] at p n ⊢
  let P := encodeFormula a
  let W := encodeFormula w
  have hp : IsFormula ℒₒᵣ P := (encode_signed a).1
  have hw : IsFormula ℒₒᵣ W := (encode_signed w).1
  have eq : encodeFormula (Code.neg a) = Bootstrapping.neg ℒₒᵣ P := by
    exact (show encodeFormula (Code.neg a) = encodeComplement a from by
      simp [encodeFormula,encodeComplement,formulaPair_neg]).trans (encode_signed a).2.2
  rw [eq] at n
  obtain ⟨d,hd⟩ := p
  obtain ⟨e,he⟩ := n
  obtain ⟨i,hi⟩ := proof_nativeOr (by simpa using hp : IsFormula ℒₒᵣ (Bootstrapping.neg ℒₒᵣ P)) hw he
  exact ⟨_,FinitePAProof.mpProofCode_ok hp hw hi hd⟩

end PropSnd.NumeralRule.WitnessVectorBase
