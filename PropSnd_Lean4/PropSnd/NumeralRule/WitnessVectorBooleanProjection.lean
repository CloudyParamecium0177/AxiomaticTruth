import PropSnd.NumeralRule.WitnessVectorJointLogic
import PropSnd.NumeralRule.FinitePremiseReverse
import PropSnd.NumeralRule.HistoryTableReadout

namespace PropSnd.NumeralRule.WitnessVectorBase
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.NamedEncode PropSnd.NumeralRule.WitnessTable
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem vector_base_of_entry {k a : V} (h : hasEntry k a) : VBase k a := by
  obtain ⟨i,hi,eq⟩ := h
  rw [vector_base_iff]
  refine ⟨_,FinitePAProof.proof_listed (encode_signed a).1 ?_⟩
  rw [listed_encodePremises]
  refine ⟨i,?_,?_⟩
  · simpa [(vectorToSeq_spec k).2.1] using hi
  · rw [(vectorToSeq_spec k).2.2 i hi,eq]

private theorem native_and_projection (K p q : V) (hp : IsFormula ℒₒᵣ p)
    (hq : IsFormula ℒₒᵣ q) (left : Bool) :
    FinitePAProof.Provable K (qqOr (Bootstrapping.neg ℒₒᵣ (qqAnd p q)) (if left then p else q)) := by
  let np := Bootstrapping.neg ℒₒᵣ p
  let nq := Bootstrapping.neg ℒₒᵣ q
  let target := if left then p else q
  let C := qqOr np nq
  let s : V := {qqOr C target}
  let r := insert C (insert target s)
  let u := insert np (insert nq r)
  let d₀ := axL u target
  let d₁ := orIntro r np nq d₀
  let d₂ := orIntro s C target d₁
  have ht : IsFormula ℒₒᵣ target := by cases left <;> simp [target,hp,hq]
  have hn : Bootstrapping.neg ℒₒᵣ (qqAnd p q) = C :=
    neg_and hp.isUFormula hq.isUFormula
  have d0 : FinitePAProof.Derivation K d₀ := by
    apply (FinitePAProof.derivation_cases _ _).mpr
    refine ⟨by simp [d₀,u,r,s,C,np,nq,hp,hq,ht],Or.inl ?_⟩
    exact ⟨u,target,rfl,by simp [u,r],by cases left <;> simp [u,r,target,np,nq]⟩
  have d1 : FinitePAProof.Derivation K d₁ := by
    apply (FinitePAProof.derivation_cases _ _).mpr
    refine ⟨by simp [d₁,r,s,C,np,nq,hp,hq,ht],?_⟩
    right; right; right; left
    exact ⟨r,np,nq,d₀,rfl,by simp [r,C],by simp [d₀,u],d0⟩
  have d2 : FinitePAProof.Derivation K d₂ := by
    apply (FinitePAProof.derivation_cases _ _).mpr
    refine ⟨by simp [d₂,s,C,np,nq,hp,hq,ht],?_⟩
    right; right; right; left
    exact ⟨s,C,target,d₁,rfl,by simp [s],by simp [d₁,r],d1⟩
  refine ⟨d₂,?_,d2⟩
  simp [d₂,s,hn,target]

theorem vector_base_and_projection {k p q : V} (left : Bool)
    (h : VBase k (Code.and p q)) : VBase k (if left then p else q) := by
  have hp := (encode_signed p).1
  have hq := (encode_signed q).1
  obtain ⟨d,hd⟩ := (vector_base_iff _ _).mp h
  have hc : encodeFormula (Code.and p q) = qqAnd (encodeFormula p) (encodeFormula q) := by
    simp [encodeFormula,formulaPair_and]
  rw [hc] at hd
  rcases native_and_projection (encodePremises (vectorToSeq k)) _ _ hp hq left with ⟨e,he⟩
  apply (vector_base_iff _ _).mpr
  have t : (if left then encodeFormula p else encodeFormula q) =
    encodeFormula (if left then p else q) := by cases left <;> rfl
  rw [t] at he
  exact ⟨_,FinitePAProof.mpProofCode_ok (by simp [hp,hq]) (encode_signed _).1 he hd⟩

end
end PropSnd.NumeralRule.WitnessVectorBase
