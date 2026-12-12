import PropSnd.NumeralRule.WitnessTupleSeed

namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.NamedEncode PropSnd.NumeralRule.WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 800000

theorem vector_base_listed {k p i : V} (hi : i<len k) (hp : nth k i=p) : VBase k p := by
  rw [vector_base_iff]
  let K := vectorToSeq k
  have hi' : i<lh K := (vectorToSeq_spec k).2.1.symm ▸ hi
  have hL : FinitePAProof.Listed (encodePremises K) (encodeFormula p) := by
    rw [listed_encodePremises]
    exact ⟨i,hi',by rw [(vectorToSeq_spec k).2.2 i hi,hp]⟩
  exact ⟨_,FinitePAProof.proof_listed (encode_signed p).1 hL⟩

local instance vectorBase_def :
    Language.DefinableRel ℒₒᵣ (VBase (V:=V)) := by
  refine ⟨Rewriting.emb vectorNamedProvability,?_⟩
  intro v
  have he : (![v 0,v 1] : Fin 2 → V) = v := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.cases rfl (fun j => Fin.elim0 j) j
  rw [Semiformula.Evalm,Semiformula.eval_emb]
  change Semiformula.Evalbm V v vectorNamedProvability ↔ Semiformula.Evalbm V ![v 0,v 1] vectorNamedProvability
  rw [he]

/-- Ordinary proof existence of both guides at every internal suffix stage, from
the isolated one-prepend rule. The inductions here are model-internal PA. -/
theorem tupleProofFold_of_step {k r t u y n s : V}
    (h : TupleFold r t u y n s) (hn : n≤len r)
    (hr : ∀ i < len r, let p := nth r i; Sent p ∧ (exTagP .arg).eval p=1 ∧
      (∃ j < len k, nth k j=p))
    (hStep : ∀ g a p tail,
      (g=t ∧ a=u ∨ g=u ∧ a=t) → Sent p → (exTagP .arg).eval p=1 →
      Only a tail → VBase k p → VBase k (exQ a tail) →
        VBase k (exQ g (tuplePrepend g a y p tail))) :
    ∀ j ≤ n, VBase k (exQ t (π₁ (nth s j))) ∧ VBase k (exQ u (π₂ (nth s j))) := by
  apply paInd
  · unfold exQ
    arith_def
  · intro _
    rw [h.2.1,pi₁_pair,pi₂_pair]
    exact ⟨vector_tuple_zero k t,vector_tuple_zero k u⟩
  · intro j ih hj
    have hlt : j < n := lt_of_lt_of_le (lt_add_one j) hj
    have hpos : 0 < len r := (zero_le j).trans_lt (hlt.trans_le hn)
    let i := len r-(j+1)
    have hi : i < len r := tsub_lt_self hpos ((zero_le j).trans_lt (lt_add_one j))
    obtain ⟨hSent,hTag,v,hv,hLit⟩ := hr i hi
    obtain ⟨hT,hU⟩ := tupleFold_scope h (fun a ha => ⟨(hr a ha).1,(hr a ha).2.1⟩) hn _ hlt.le
    obtain ⟨ihT,ihU⟩ := ih hlt.le
    have hP := vector_base_listed hv hLit
    rw [h.2.2 j hlt]
    simp only [tupleFoldStep,pi₁_pair,pi₂_pair]
    exact ⟨hStep t u _ _ (.inl ⟨rfl,rfl⟩) hSent hTag hU hP ihU,
      hStep u t _ _ (.inr ⟨rfl,rfl⟩) hSent hTag hT hP ihT⟩

end
end PropSnd.NumeralRule.WitnessTable
