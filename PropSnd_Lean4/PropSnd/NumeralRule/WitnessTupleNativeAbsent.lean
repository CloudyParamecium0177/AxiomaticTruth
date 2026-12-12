import PropSnd.NumeralRule.NativeAbstractionClosed

namespace PropSnd.NumeralRule.NamedEncode
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic NativeAbstraction PropSnd.Definability
open scoped LO.FirstOrder.Arithmetic
set_option maxHeartbeats 2600000
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
open private stack_unique stackZero_exists nativeZero_ne_fvar from PropSnd.NumeralRule.NativeClosedByInstantiation

private theorem absTerm_fixed_of_inst {d t : V} (x : V) (ht : IsSemiterm ℒₒᵣ d t)
    (h : ∀ w, Stack d (nativeZero : V) w →
      termSubst ℒₒᵣ w (absTerm d x t) = t) :
    ∀ e, absTerm e x t = t := by
  let P := fun t : V => IsSemiterm ℒₒᵣ d t →
    (∀ w, Stack d (nativeZero : V) w → termSubst ℒₒᵣ w (absTerm d x t) = t) →
    ∀ e, absTerm e x t = t
  suffices hh : ∀ b : V, ∀ t < b, P t from hh (t+1) t (lt_add_one t) ht h
  apply paInd
  · unfold P; arith_def
  · intro t ht; exact (not_lt_of_ge (zero_le t) ht).elim
  · intro b ih t hlt ht h e
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hlt) with he | eq
    · exact ih t he ht h e
    subst t
    rcases (IsSemiterm.case_iff (L:=ℒₒᵣ)).mp ht with ⟨z,_,eq⟩ | ⟨z,eq⟩ | ⟨k,f,v,hf,hv,eq⟩
    · subst b; simp
    · subst b
      by_cases ne : z=x
      · subst z
        obtain ⟨w,hw⟩ := stackZero_exists (V:=V) d
        have e := h w hw
        simp only [absTerm_fvar,if_true,termSubst_bvar,hw.value] at e
        exact (nativeZero_ne_fvar x e).elim
      · simp [absTerm_fvar,ne]
    · subst b
      rw [absTerm_func e x hf hv.isUTerm]
      congr 1
      apply nth_ext' k (absTerms_len e x hv.isUTerm) hv.isUTerm.1.symm
      intro i hi
      rw [absTerms_nth e x hv.isUTerm hi]
      suffices H : ∀ w, Stack d (nativeZero : V) w → termSubst ℒₒᵣ w (absTerm d x v.[i]) = v.[i] from
        ih _ (nth_lt_qqFunc_of_lt (by simpa only [←hv.isUTerm.1] using hi)) (hv.nth hi) H e
      intro w hw
      have ha := absTerms_arity x hv
      have e := h w hw
      rw [absTerm_func d x hf hv.isUTerm,termSubst_func hf ha.isUTerm,qqFunc_inj] at e
      have ee := congrArg (fun q : V => q.[i]) e.2.2
      simpa only [nth_termSubstVec ha.isUTerm hi,absTerms_nth d x hv.isUTerm hi] using ee

private theorem absTerms_fixed_of_inst {d k v : V} (x : V) (hv : IsSemitermVec ℒₒᵣ k d v)
    (h : ∀ w, Stack d (nativeZero : V) w →
      termSubstVec ℒₒᵣ k w (absTerms d x k v) = v) :
    ∀ e, absTerms e x k v = v := by
  intro e
  apply nth_ext' k (absTerms_len e x hv.isUTerm) hv.isUTerm.1.symm
  intro i hi
  rw [absTerms_nth e x hv.isUTerm hi]
  suffices H : ∀ w, Stack d (nativeZero : V) w → termSubst ℒₒᵣ w (absTerm d x v.[i]) = v.[i] from
    absTerm_fixed_of_inst x (hv.nth hi) H e
  intro w hw
  have e := congrArg (fun z : V => z.[i]) (h w hw)
  simpa only [nth_termSubstVec (absTerms_arity x hv).isUTerm hi,absTerms_nth d x hv.isUTerm hi] using e

theorem abstractFree_fixed_of_inst {d p : V} (x : V) (hp : IsSemiformula ℒₒᵣ d p)
    (h : ∀ w, Stack d (nativeZero : V) w →
      subst ℒₒᵣ w (abstractFree d x p) = p) : ∀ e, abstractFree e x p = p := by
  let P := fun p : V => ∀ d, IsSemiformula ℒₒᵣ d p →
    (∀ w, Stack d (nativeZero : V) w → subst ℒₒᵣ w (abstractFree d x p) = p) →
    ∀ e, abstractFree e x p = p
  have hs : termBShift ℒₒᵣ (nativeZero : V) = nativeZero := by
    rw [nativeZero_eq,←successorNumeral_zero]
    exact successorNumeral_termBShift 0
  suffices hh : ∀ b : V, ∀ p < b, P p from hh (p+1) p (lt_add_one p) d hp h
  apply paInd
  · unfold P; arith_def
  · intro p hp; exact (not_lt_of_ge (zero_le p) hp).elim
  · intro b ih p hlt d hpLegal h e
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hlt) with he | eq
    · exact ih p he d hpLegal h e
    subst p
    rcases (IsSemiformula.case_iff (L:=ℒₒᵣ)).mp hpLegal with ⟨k,R,v,hR,hv,eq⟩ | ⟨k,R,v,hR,hv,eq⟩ |
       eq | eq | ⟨p,q,hp,hq,eq⟩ | ⟨p,q,hp,hq,eq⟩ | ⟨p,hp,eq⟩ | ⟨p,hp,eq⟩
    · subst b
      rw [abstractFree_rel e x hR hv.isUTerm]
      congr 1
      apply absTerms_fixed_of_inst x hv _ e
      intro w hw
      have f := h w hw
      rw [abstractFree_rel d x hR hv.isUTerm,substs_rel hR (absTerms_arity x hv).isUTerm,qqRel_inj] at f
      exact f.2.2
    · subst b
      rw [abstractFree_nrel e x hR hv.isUTerm]
      congr 1
      apply absTerms_fixed_of_inst x hv _ e
      intro w hw
      have f := h w hw
      rw [abstractFree_nrel d x hR hv.isUTerm,substs_nrel hR (absTerms_arity x hv).isUTerm,qqNRel_inj] at f
      exact f.2.2
    · subst b; exact abstractFree_verum e x
    · subst b; exact abstractFree_falsum e x
    · subst b
      have e' (w : V) (hw : Stack d nativeZero w) :
          subst ℒₒᵣ w (abstractFree d x p) = p ∧ subst ℒₒᵣ w (abstractFree d x q) = q := by
        have f := h w hw
        rw [abstractFree_and d x hp.isUFormula hq.isUFormula,
          substs_and (abstractFree_arity x hp).isUFormula (abstractFree_arity x hq).isUFormula,qqAnd_inj] at f
        exact f
      rw [abstractFree_and e x hp.isUFormula hq.isUFormula,ih p (lt_K!_left p q) d hp (fun w hw => (e' w hw).1) e,
        ih q (lt_K!_right p q) d hq (fun w hw => (e' w hw).2) e]
    · subst b
      have e' (w : V) (hw : Stack d nativeZero w) :
          subst ℒₒᵣ w (abstractFree d x p) = p ∧ subst ℒₒᵣ w (abstractFree d x q) = q := by
        have f := h w hw
        rw [abstractFree_or d x hp.isUFormula hq.isUFormula,
          substs_or (abstractFree_arity x hp).isUFormula (abstractFree_arity x hq).isUFormula,qqOr_inj] at f
        exact f
      rw [abstractFree_or e x hp.isUFormula hq.isUFormula,ih p (lt_or_left p q) d hp (fun w hw => (e' w hw).1) e,
        ih q (lt_or_right p q) d hq (fun w hw => (e' w hw).2) e]
    · subst b
      rw [abstractFree_all e x hp.isUFormula]
      congr 1
      apply ih p (lt_forall p) (d+1) hp _ (e+1)
      intro u hu
      obtain ⟨w,hw⟩ := stackZero_exists (V:=V) d
      have ee := h w hw
      rw [abstractFree_all d x hp.isUFormula,substs_all (abstractFree_arity x hp).isUFormula,qqAll_inj] at ee
      rw [stack_unique hu (hw.qVec hs)]
      exact ee
    · subst b
      rw [abstractFree_ex e x hp.isUFormula]
      congr 1
      apply ih p (lt_exists p) (d+1) hp _ (e+1)
      intro u hu
      obtain ⟨w,hw⟩ := stackZero_exists (V:=V) d
      have ee := h w hw
      rw [abstractFree_ex d x hp.isUFormula,substs_ex (abstractFree_arity x hp).isUFormula,qqEx_inj] at ee
      rw [stack_unique hu (hw.qVec hs)]
      exact ee

theorem abstractFree_of_old_absent {p x : V} (h : Code.replace x (Code.num 0) p = p) :
    ∀ d, abstractFree d x (encodeFormula p) = encodeFormula p := by
  apply abstractFree_fixed_of_inst x (encode_signed p).1
  intro w hw
  have hs : Stack 0 (nativeZero : V) (?[nativeZero]) := stack₀ _ (by simp [nativeZero_eq])
  rw [stack_unique hw hs]
  change substs1 ℒₒᵣ (nativeZero : V) (abstractFree 0 x (encodeFormula p)) = encodeFormula p
  rw [nativeZero_eq,←successorNumeral_zero,instantiate_encodeFormula,h]

end
end PropSnd.NumeralRule.NamedEncode
