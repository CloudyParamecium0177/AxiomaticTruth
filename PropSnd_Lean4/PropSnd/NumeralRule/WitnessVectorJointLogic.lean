import PropSnd.NumeralRule.WitnessVectorOrdinaryLogic
import PropSnd.NumeralRule.NativeUniversalElimPR

namespace PropSnd.NumeralRule.WitnessVectorBase
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.Definability (successorNumeral)
open PropSnd.NumeralRule.NamedEncode PropSnd.NumeralRule.NativeAbstraction
open scoped LO.FirstOrder.Arithmetic
noncomputable section
local instance : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1200000

open private appended_axiom from PropSnd.NumeralRule.SingleDeductionExactPR in
theorem vector_base_axiom (k v : V) : VBase (concat k v) v := by
  rw [vector_base_iff,vectorToSeq_append,encodePremises_append (vectorToSeq_spec k).1]
  exact ⟨_,appended_axiom (encodePremises_exact _).1 (encode_signed v).1⟩

theorem vector_base_mp {k p q : V} :
    VBase k (imp p q) → VBase k p → VBase k q := by
  rw [vector_base_iff,vector_base_iff,vector_base_iff,encode_oldImp]
  rintro ⟨d,hd⟩ ⟨s,hs⟩
  exact ⟨_,FinitePAProof.mpProofCode_ok (encode_signed p).1 (encode_signed q).1 hd hs⟩

theorem vector_base_and {k p q : V} :
    VBase k p → VBase k q → VBase k (Code.and p q) := by
  rw [vector_base_iff,vector_base_iff,vector_base_iff,
    show encodeFormula (Code.and p q) = qqAnd (encodeFormula p) (encodeFormula q) by
      simp [encodeFormula,formulaPair_and]]
  rintro ⟨d,hd⟩ ⟨s,hs⟩
  exact ⟨_,FinitePAProof.conjProofCode_ok (encode_signed p).1 (encode_signed q).1 hd hs⟩

theorem vector_base_and_intro {p q : V} (hp : Sent p) (hq : Sent q) (k : V) :
    VBase k (imp p (imp q (Code.and p q))) := by
  apply (vector_base_deduction hp).mp
  apply (vector_base_deduction hq).mp
  exact vector_base_and (vector_base_append_mono _ _ _ (vector_base_axiom _ _))
    (vector_base_axiom _ _)

theorem vector_base_vacuous_terminal {p : V} (hp : Sent p) (k : V) :
    VBase k (imp (allQ 0 p) p) := by
  apply (vector_base_deduction (sent_all (fun x r _ => hp x r))).mp
  rw [vector_base_iff]
  let m := abstractFree 0 0 (encodeFormula p)
  have hm : IsSemiformula ℒₒᵣ 1 m := by
    simpa [m] using abstractFree_arity (0:V) (encode_signed p).1
  obtain ⟨d,hd⟩ := (vector_base_iff (concat k (allQ 0 p)) (allQ 0 p)).mp (vector_base_axiom k _)
  rw [encode_oldAll] at hd
  have he : substs1 ℒₒᵣ (successorNumeral (0:V)) m = encodeFormula p := by
    rw [show m = abstractFree 0 0 (encodeFormula p) from rfl,
      instantiate_encodeFormula, hp 0 (num 0)]
  have hT : IsTerm ℒₒᵣ (successorNumeral (0:V)) := by
    rw [← encode_numeral]
    exact encodeTerm_arity (0:V) (num 0)
  exact ⟨_,FinitePAProof.universalElimCode_ok hm hT he.symm hd⟩

theorem vector_base_forallAndProj (k m n : V) (b : Bool) :
    VBase k (imp (allQ 0 (Code.and m n)) (allQ 0 (if b then m else n))) := by
  rw [vector_base_iff, encode_oldImp, encode_oldAll,encode_oldAll,
    show encodeFormula (Code.and m n) = qqAnd (encodeFormula m) (encodeFormula n) by
      simp [encodeFormula,formulaPair_and],
    abstractFree_and _ _ (encode_signed m).1.isUFormula (encode_signed n).1.isUFormula]
  have hm : IsSemiformula ℒₒᵣ 1 (abstractFree 0 0 (encodeFormula m)) := by
    simpa using abstractFree_arity (0:V) (encode_signed m).1
  have hn : IsSemiformula ℒₒᵣ 1 (abstractFree 0 0 (encodeFormula n)) := by
    simpa using abstractFree_arity (0:V) (encode_signed n).1
  cases b
  · exact forallAndProjection _ _ _ hm hn false
  · exact forallAndProjection _ _ _ hm hn true

theorem vector_base_postcompose {k a p q : V} (ha : Sent a)
    (h₁ : VBase k (imp a p)) (h₂ : VBase k (imp p q)) : VBase k (imp a q) := by
  apply (vector_base_deduction ha).mp
  exact vector_base_mp (vector_base_append_mono _ _ _ h₂)
    (vector_base_mp (vector_base_append_mono _ _ _ h₁) (vector_base_axiom _ _))

theorem vector_base_terminal_join {k m n p q : V}
    (hc : Sent (allQ 0 (Code.and m n)))
    (hP : VBase k (imp (allQ 0 m) p))
    (hQ : VBase k (imp (allQ 0 n) q)) :
    VBase k (imp (allQ 0 (Code.and m n)) (Code.and p q)) := by
  let C := allQ 0 (Code.and m n)
  have hp : VBase k (imp C p) := vector_base_postcompose hc
    (vector_base_forallAndProj k m n true) hP
  have hq : VBase k (imp C q) := vector_base_postcompose hc
    (vector_base_forallAndProj k m n false) hQ
  exact (vector_base_deduction hc).mp (vector_base_and
    ((vector_base_deduction hc).mpr hp) ((vector_base_deduction hc).mpr hq))

end
end PropSnd.NumeralRule.WitnessVectorBase
