import PropSnd.NumeralRule.NativeUniversalElimPR

/-! Native substitution ignores unused bound slots, including a vacuous
one at the outermost level. -/
namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem qVec_keep {n k w : V} (hw : IsUTermVec ℒₒᵣ k w) (hn : n≤k)
    (H : ∀ i < n, w.[i] = ^#i) :
    ∀ i < n+1, (qVec ℒₒᵣ w).[i] = ^#i := by
  intro i hi
  rcases zero_or_succ i with rfl | ⟨i,rfl⟩
  · simp [qVec]
  · have hi' : i < n := by simpa using hi
    have e : len w = k := hw.1.symm
    rw [qVec,nth_adjoin_succ,e,nth_termBShiftVec hw (hi'.trans_le hn),
      H i hi',termBShift_bvar (L:=ℒₒᵣ)]

theorem subst_preserves_prefix {n p : V} (hp : IsSemiformula ℒₒᵣ n p) :
    ∀ k m w, IsSemitermVec ℒₒᵣ k m w → n ≤ k → (∀ i < n, w.[i] = ^#i) → subst ℒₒᵣ w p = p := by
  apply IsSemiformula.pi1_structural_induction (L:=ℒₒᵣ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · definability
  · intro n k R v hr hv k' m w _ _ h
    rw [substs_rel hr hv.isUTerm]
    congr 1
    apply nth_ext' k (len_termSubstVec hv.isUTerm) hv.isUTerm.1.symm
    intro i hi
    rw [nth_termSubstVec hv.isUTerm hi,termSubst_eq_self (hv.nth hi) h]
  · intro n k R v hr hv k' m w _ _ h
    rw [substs_nrel hr hv.isUTerm]
    congr 1
    apply nth_ext' k (len_termSubstVec hv.isUTerm) hv.isUTerm.1.symm
    intro i hi
    rw [nth_termSubstVec hv.isUTerm hi,termSubst_eq_self (hv.nth hi) h]
  · intro d k m w _ _ _; simp
  · intro d k m w _ _ _; simp
  · intro n p q hp hq ihp ihq k m w hw H h
    rw [substs_and hp.isUFormula hq.isUFormula,ihp k m w hw H h,ihq k m w hw H h]
  · intro n p q hp hq ihp ihq k m w hw H h
    rw [substs_or hp.isUFormula hq.isUFormula,ihp k m w hw H h,ihq k m w hw H h]
  · intro n p hp ih k m w hw H h
    rw [substs_all hp.isUFormula,ih _ _ _ hw.qVec (add_le_add_right H _) (qVec_keep hw.isUTerm H h)]
  · intro n p hp ih k m w hw H h
    rw [substs_ex hp.isUFormula,ih _ _ _ hw.qVec (add_le_add_right H _) (qVec_keep hw.isUTerm H h)]

theorem vacuous_substs1 {p t : V} (hp : IsFormula ℒₒᵣ p) (ht : IsTerm ℒₒᵣ t) :
    substs1 ℒₒᵣ t p = p :=
  subst_preserves_prefix hp 1 0 (?[t]) (by simpa using ht) (zero_le _) (by simp)

end
end PropSnd.NumeralRule.FinitePAProof
