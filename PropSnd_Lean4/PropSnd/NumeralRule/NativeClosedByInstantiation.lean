import PropSnd.NumeralRule.NamedFormulaInstantiate
import PropSnd.Definability.SuccessorNumeralCompat

/-! Recover native syntactic closure from invariance under every fresh-free
abstraction followed by substitution of zero. -/
namespace PropSnd.NumeralRule.NamedEncode
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic NativeAbstraction PropSnd.Definability
open scoped LO.FirstOrder.Arithmetic
set_option maxHeartbeats 2500000
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem stack_unique {d r w u : V} (hw : Stack d r w) (hu : Stack d r u) : w=u := by
  apply nth_ext' (d+1) hw.legal.isUTerm.1.symm hu.legal.isUTerm.1.symm
  intro i hi
  rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with h | rfl
  · rw [hw.keep i h,hu.keep i h]
  · rw [hw.value,hu.value]

private theorem stackZero_exists (d : V) : ∃ w, Stack d (nativeZero : V) w := by
  have hs : termBShift ℒₒᵣ (nativeZero : V) = nativeZero := by
    rw [nativeZero_eq,←successorNumeral_zero]
    exact successorNumeral_termBShift 0
  induction d using paInd
  · arith_def
  case z => exact ⟨_,stack₀ _ (by simp [nativeZero_eq])⟩
  case step d ih =>
    obtain ⟨w,hw⟩ := ih
    exact ⟨_,hw.qVec hs⟩

private theorem nativeZero_ne_fvar (z : V) : nativeZero ≠ ^&z := by
  intro h
  have k := congrArg (fun q : V => π₁ (q-1)) h
  simp [nativeZero,qqFvar,qqFunc] at k

private theorem termShift_fixed_of_insts {d t : V} (ht : IsSemiterm ℒₒᵣ d t)
    (h : ∀ x w, Stack d (nativeZero : V) w →
      termSubst ℒₒᵣ w (absTerm d x t) = t) :
    termShift ℒₒᵣ t = t := by
  let P := fun t : V => IsSemiterm ℒₒᵣ d t →
    (∀ x w, Stack d (nativeZero : V) w → termSubst ℒₒᵣ w (absTerm d x t) = t) →
    termShift ℒₒᵣ t = t
  suffices hh : ∀ b : V, ∀ t < b, P t from hh (t+1) t (lt_add_one t) ht h
  apply paInd
  · unfold P; arith_def
  · intro t ht; exact (not_lt_of_ge (zero_le t) ht).elim
  · intro b ih t hlt ht h
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hlt) with he | eq
    · exact ih t he ht h
    subst t
    rcases (IsSemiterm.case_iff (L:=ℒₒᵣ)).mp ht with ⟨z,_,eq⟩ | ⟨z,eq⟩ | ⟨k,f,v,hf,hv,eq⟩
    · subst b; simp
    · subst b
      obtain ⟨w,hw⟩ := stackZero_exists d
      have e := h z w hw
      simp only [absTerm_fvar,if_true,termSubst_bvar,hw.value] at e
      exact (nativeZero_ne_fvar z e).elim
    · subst b
      rw [termShift_func hf hv.isUTerm]
      congr 1
      apply nth_ext' k (len_termShiftVec hv.isUTerm) hv.isUTerm.1.symm
      intro i hi
      rw [nth_termShiftVec hv.isUTerm hi]
      apply ih _ (nth_lt_qqFunc_of_lt (by simpa only [←hv.isUTerm.1] using hi)) (hv.nth hi)
      intro x w hw
      have ha := absTerms_arity x hv
      have e := h x w hw
      rw [absTerm_func d x hf hv.isUTerm,termSubst_func hf ha.isUTerm,qqFunc_inj] at e
      have ee := congrArg (fun q : V => q.[i]) e.2.2
      simpa only [nth_termSubstVec ha.isUTerm hi,absTerms_nth d x hv.isUTerm hi] using ee

private theorem termShiftVec_fixed_of_insts {d k v : V} (hv : IsSemitermVec ℒₒᵣ k d v)
    (h : ∀ x w, Stack d (nativeZero : V) w →
      termSubstVec ℒₒᵣ k w (absTerms d x k v) = v) :
    termShiftVec ℒₒᵣ k v = v := by
  apply nth_ext' k (len_termShiftVec hv.isUTerm) hv.isUTerm.1.symm
  intro i hi
  rw [nth_termShiftVec hv.isUTerm hi]
  apply termShift_fixed_of_insts (hv.nth hi)
  intro x w hw
  have e := congrArg (fun z : V => z.[i]) (h x w hw)
  simpa only [nth_termSubstVec (absTerms_arity x hv).isUTerm hi,absTerms_nth d x hv.isUTerm hi] using e

theorem shift_fixed_of_insts {d p : V} (hp : IsSemiformula ℒₒᵣ d p)
    (h : ∀ x w, Stack d (nativeZero : V) w →
      subst ℒₒᵣ w (abstractFree d x p) = p) : shift ℒₒᵣ p = p := by
  let P := fun p : V => ∀ d, IsSemiformula ℒₒᵣ d p →
    (∀ x w, Stack d (nativeZero : V) w → subst ℒₒᵣ w (abstractFree d x p) = p) →
    shift ℒₒᵣ p = p
  have hs : termBShift ℒₒᵣ (nativeZero : V) = nativeZero := by
    rw [nativeZero_eq,←successorNumeral_zero]
    exact successorNumeral_termBShift 0
  suffices hh : ∀ b : V, ∀ p < b, P p from hh (p+1) p (lt_add_one p) d hp h
  apply paInd
  · unfold P; arith_def
  · intro p hp; exact (not_lt_of_ge (zero_le p) hp).elim
  · intro b ih p hlt d hpLegal h
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hlt) with he | eq
    · exact ih p he d hpLegal h
    subst p
    rcases (IsSemiformula.case_iff (L:=ℒₒᵣ)).mp hpLegal with ⟨k,R,v,hR,hv,e⟩ | ⟨k,R,v,hR,hv,e⟩ |
       e | e | ⟨p,q,hp,hq,e⟩ | ⟨p,q,hp,hq,e⟩ | ⟨p,hp,e⟩ | ⟨p,hp,e⟩
    · subst b
      rw [shift_rel hR hv.isUTerm]
      congr 1
      apply termShiftVec_fixed_of_insts hv
      intro x w hw
      have f := h x w hw
      rw [abstractFree_rel d x hR hv.isUTerm,substs_rel hR (absTerms_arity x hv).isUTerm,qqRel_inj] at f
      exact f.2.2
    · subst b
      rw [shift_nrel hR hv.isUTerm]
      congr 1
      apply termShiftVec_fixed_of_insts hv
      intro x w hw
      have f := h x w hw
      rw [abstractFree_nrel d x hR hv.isUTerm,substs_nrel hR (absTerms_arity x hv).isUTerm,qqNRel_inj] at f
      exact f.2.2
    · subst b; simp
    · subst b; simp
    · subst b
      have h' (x w : V) (hw : Stack d nativeZero w) :=
        h x w hw
      have e' (x w : V) (hw : Stack d nativeZero w) :
          subst ℒₒᵣ w (abstractFree d x p) = p ∧ subst ℒₒᵣ w (abstractFree d x q) = q := by
        have e := h' x w hw
        rw [abstractFree_and d x hp.isUFormula hq.isUFormula,
          substs_and (abstractFree_arity x hp).isUFormula (abstractFree_arity x hq).isUFormula,qqAnd_inj] at e
        exact e
      rw [shift_and hp.isUFormula hq.isUFormula,ih p (lt_K!_left p q) d hp (fun x w hw => (e' x w hw).1),
        ih q (lt_K!_right p q) d hq (fun x w hw => (e' x w hw).2)]
    · subst b
      have e' (x w : V) (hw : Stack d nativeZero w) :
          subst ℒₒᵣ w (abstractFree d x p) = p ∧ subst ℒₒᵣ w (abstractFree d x q) = q := by
        have e := h x w hw
        rw [abstractFree_or d x hp.isUFormula hq.isUFormula,
          substs_or (abstractFree_arity x hp).isUFormula (abstractFree_arity x hq).isUFormula,qqOr_inj] at e
        exact e
      rw [shift_or hp.isUFormula hq.isUFormula,ih p (lt_or_left p q) d hp (fun x w hw => (e' x w hw).1),
        ih q (lt_or_right p q) d hq (fun x w hw => (e' x w hw).2)]
    · subst b
      rw [shift_all hp.isUFormula]
      congr 1
      apply ih p (lt_forall p) (d+1) hp
      intro x u hu
      obtain ⟨w,hw⟩ := stackZero_exists d
      have ee := h x w hw
      rw [abstractFree_all d x hp.isUFormula,substs_all (abstractFree_arity x hp).isUFormula,qqAll_inj] at ee
      rw [stack_unique hu (hw.qVec hs)]
      exact ee
    · subst b
      rw [shift_ex hp.isUFormula]
      congr 1
      apply ih p (lt_exists p) (d+1) hp
      intro x u hu
      obtain ⟨w,hw⟩ := stackZero_exists d
      have ee := h x w hw
      rw [abstractFree_ex d x hp.isUFormula,substs_ex (abstractFree_arity x hp).isUFormula,qqEx_inj] at ee
      rw [stack_unique hu (hw.qVec hs)]
      exact ee

theorem encodeFormula_closed_shift {p : V} (hp : Code.Sent p) :
    shift ℒₒᵣ (encodeFormula p) = encodeFormula p := by
  apply shift_fixed_of_insts (encode_signed p).1
  intro x w hw
  rw [stack_unique hw (stack₀ _ (by simp [nativeZero_eq])),nativeZero_eq,←successorNumeral_zero]
  exact (instantiate_encodeFormula x 0 p).trans (congrArg encodeFormula (hp x (Code.num 0)))

end
end PropSnd.NumeralRule.NamedEncode
