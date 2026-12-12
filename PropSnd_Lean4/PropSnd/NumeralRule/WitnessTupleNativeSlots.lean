import PropSnd.NumeralRule.WitnessTupleNativeAbsent
import PropSnd.NumeralRule.NativeFixedCapture

namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.NumeralRule.NamedEncode PropSnd.NumeralRule.NativeAbstraction
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1700000

private def SlotMap (d e n w : V) : Prop :=
  IsSemitermVec ℒₒᵣ (d+1) n w ∧ (∀ i<d, w.[i] = ^#i) ∧ w.[d] = ^#e

private theorem slotMap_q {d e n w : V} (h : SlotMap d e n w) :
    SlotMap (d+1) (e+1) (n+1) (qVec ℒₒᵣ w) := by
  refine ⟨h.1.qVec,?_,?_⟩
  · intro i hi
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · simp [qVec]
    · have hj := (add_lt_add_iff_right 1).mp hi
      rw [qVec,nth_adjoin_succ,←h.1.isUTerm.1,nth_termBShiftVec h.1.isUTerm (hj.trans (lt_add_one _)),h.2.1 j hj,termBShift_bvar (L:=ℒₒᵣ)]
  · rw [qVec,nth_adjoin_succ,←h.1.isUTerm.1,nth_termBShiftVec h.1.isUTerm (lt_add_one _),h.2.2,termBShift_bvar (L:=ℒₒᵣ)]

private theorem term_slot {d e n w : V} (x : V) (hw : SlotMap d e n w) :
    ∀ t, IsSemiterm ℒₒᵣ d t →
      termSubst ℒₒᵣ w (absTerm d x t) = absTerm e x t := by
  let P := fun t : V => IsSemiterm ℒₒᵣ d t →
    termSubst ℒₒᵣ w (absTerm d x t) = absTerm e x t
  suffices hh : ∀ b : V, ∀ t < b, P t from fun t ht => hh (t+1) t (lt_add_one t) ht
  apply paInd
  · unfold P; arith_def
  · intro t ht; exact (not_lt_of_ge (zero_le t) ht).elim
  · intro b ih t hi ht
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with h | rfl
    · exact ih t h ht
    rcases (IsSemiterm.case_iff (L:=ℒₒᵣ)).mp ht with ⟨z,hz,rfl⟩ | ⟨z,rfl⟩ | ⟨k,f,v,hf,hv,rfl⟩
    · simp [hw.2.1 z hz]
    · by_cases h : z=x
      · simp [h,hw.2.2]
      · simp [h]
    · rw [absTerm_func d x hf hv.isUTerm,absTerm_func e x hf hv.isUTerm,
        termSubst_func hf (absTerms_arity x hv).isUTerm]
      congr 1
      apply nth_ext' k (len_termSubstVec (absTerms_arity x hv).isUTerm) (absTerms_len e x hv.isUTerm)
      intro i hi
      rw [nth_termSubstVec (absTerms_arity x hv).isUTerm hi,absTerms_nth d x hv.isUTerm hi,absTerms_nth e x hv.isUTerm hi]
      exact ih _ (nth_lt_qqFunc_of_lt (by simpa only [←hv.isUTerm.1] using hi)) (hv.nth hi)

private theorem terms_slot {d e n w k v : V} (x : V) (hw : SlotMap d e n w)
    (hv : IsSemitermVec ℒₒᵣ k d v) :
    termSubstVec ℒₒᵣ k w (absTerms d x k v) = absTerms e x k v := by
  apply nth_ext' k (len_termSubstVec (absTerms_arity x hv).isUTerm) (absTerms_len e x hv.isUTerm)
  intro i hi
  rw [nth_termSubstVec (absTerms_arity x hv).isUTerm hi,absTerms_nth d x hv.isUTerm hi,absTerms_nth e x hv.isUTerm hi]
  exact term_slot x hw _ (hv.nth hi)

private theorem formula_slot {d p : V} (hp : IsSemiformula ℒₒᵣ d p) (x : V) :
    ∀ e n w, SlotMap d e n w →
      subst ℒₒᵣ w (abstractFree d x p) = abstractFree e x p := by
  let P := fun p : V => ∀ d, IsSemiformula ℒₒᵣ d p → ∀ e n w, SlotMap d e n w →
    subst ℒₒᵣ w (abstractFree d x p) = abstractFree e x p
  suffices hh : ∀ b : V, ∀ p < b, P p from hh (p+1) p (lt_add_one p) d hp
  apply paInd
  · unfold P SlotMap; arith_def
  · intro t ht; exact (not_lt_of_ge (zero_le t) ht).elim
  · intro b ih t hi d ht e n w hw
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with he | rfl
    · exact ih t he d ht _ _ _ hw
    rcases (IsSemiformula.case_iff (L:=ℒₒᵣ)).mp ht with ⟨k,R,v,hR,hv,rfl⟩ | ⟨k,R,v,hR,hv,rfl⟩ |
      rfl | rfl | ⟨p,q,hp,hq,rfl⟩ | ⟨p,q,hp,hq,rfl⟩ | ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
    · rw [abstractFree_rel d _ hR hv.isUTerm,abstractFree_rel e _ hR hv.isUTerm,
        substs_rel hR (absTerms_arity x hv).isUTerm,terms_slot x hw hv]
    · rw [abstractFree_nrel d _ hR hv.isUTerm,abstractFree_nrel e _ hR hv.isUTerm,
        substs_nrel hR (absTerms_arity x hv).isUTerm,terms_slot x hw hv]
    · simp [abstractFree_verum]
    · simp [abstractFree_falsum]
    · rw [abstractFree_and d _ hp.isUFormula hq.isUFormula,abstractFree_and e _ hp.isUFormula hq.isUFormula,
        substs_and (abstractFree_arity x hp).isUFormula (abstractFree_arity x hq).isUFormula,
        ih p (lt_K!_left p q) d hp _ _ _ hw,ih q (lt_K!_right p q) d hq _ _ _ hw]
    · rw [abstractFree_or d _ hp.isUFormula hq.isUFormula,abstractFree_or e _ hp.isUFormula hq.isUFormula,
        substs_or (abstractFree_arity x hp).isUFormula (abstractFree_arity x hq).isUFormula,
        ih p (lt_or_left p q) d hp _ _ _ hw,ih q (lt_or_right p q) d hq _ _ _ hw]
    · rw [abstractFree_all d _ hp.isUFormula,abstractFree_all e _ hp.isUFormula,
        substs_all (abstractFree_arity x hp).isUFormula,ih p (lt_forall p) (d+1) hp _ _ _ (slotMap_q hw)]
    · rw [abstractFree_ex d _ hp.isUFormula,abstractFree_ex e _ hp.isUFormula,
        substs_ex (abstractFree_arity x hp).isUFormula,ih p (lt_exists p) (d+1) hp _ _ _ (slotMap_q hw)]

theorem abstractFree_at_bound_slot (p x e : V) :
    abstractFree e x (encodeFormula p) =
      substs1 ℒₒᵣ (^#e) (abstractFree 0 x (encodeFormula p)) := by
  symm
  have h : SlotMap 0 e (e+1) (?[ (^#e : V) ]) := by
    refine ⟨by simp,fun i hi => ((zero_le i).not_gt hi).elim,by simp⟩
  exact formula_slot (encode_signed p).1 x _ _ _ h

end
end PropSnd.NumeralRule.WitnessTable
