import PropSnd.NumeralRule.WitnessTupleNativeSlots
import PropSnd.NumeralRule.NamedSuccessorTerminal

namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.NumeralRule.NamedEncode PropSnd.NumeralRule.NativeAbstraction
open PropSnd.NumeralRule.FoundationFreeNames
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 2200000

private theorem term_reabs {d x w : V} (hw : Stack d (^&x) w) :
    ∀ t, IsSemiterm ℒₒᵣ (d+1) t → absTerm d x t = t →
      absTerm d x (termSubst ℒₒᵣ w t) = t := by
  let P := fun t : V => IsSemiterm ℒₒᵣ (d+1) t → absTerm d x t = t →
    absTerm d x (termSubst ℒₒᵣ w t) = t
  suffices hh : ∀ b : V, ∀ t < b, P t from fun t ht h => hh (t+1) t (lt_add_one t) ht h
  apply paInd
  · unfold P; arith_def
  · intro t ht; exact (not_lt_of_ge (zero_le t) ht).elim
  · intro b ih t hi ht h
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with he | rfl
    · exact ih t he ht h
    rcases (IsSemiterm.case_iff (L:=ℒₒᵣ)).mp ht with ⟨z,hz,rfl⟩ | ⟨z,rfl⟩ | ⟨k,f,v,hf,hv,rfl⟩
    · rcases lt_or_eq_of_le (lt_succ_iff_le.mp hz) with hi | rfl
      · simp [hw.keep z hi]
      · simp [hw.value]
    · simpa using h
    · have hv' := (hw.legal.termSubstVec hv).isUTerm
      rw [termSubst_func hf hv.isUTerm, absTerm_func d x hf hv']
      have he : absTerms d x k v = v := by
        rw [absTerm_func d x hf hv.isUTerm,qqFunc_inj] at h
        exact h.2.2
      congr 1
      apply nth_ext' k (absTerms_len d x hv') hv.isUTerm.1.symm
      intro i hi
      rw [absTerms_nth d x hv' hi,nth_termSubstVec hv.isUTerm hi]
      have E := congrArg (fun z : V => z.[i]) he
      change (absTerms d x k v).[i] = v.[i] at E
      rw [absTerms_nth d x hv.isUTerm hi] at E
      exact ih _ (nth_lt_qqFunc_of_lt (by simpa only [←hv.isUTerm.1] using hi)) (hv.nth hi) E

private theorem terms_reabs {d x w k v : V} (hw : Stack d (^&x) w) (hv : IsSemitermVec ℒₒᵣ k (d+1) v)
    (h : absTerms d x k v = v) :
    absTerms d x k (termSubstVec ℒₒᵣ k w v) = v := by
  have hv' := (hw.legal.termSubstVec hv).isUTerm
  apply nth_ext' k (absTerms_len d x hv') hv.isUTerm.1.symm
  intro i hi
  rw [absTerms_nth d x hv' hi,nth_termSubstVec hv.isUTerm hi]
  have he := congrArg (fun z : V => z.[i]) h
  change (absTerms d x k v).[i] = v.[i] at he
  rw [absTerms_nth d x hv.isUTerm hi] at he
  exact term_reabs hw _ (hv.nth hi) he

private theorem formula_reabs {p : V} (x : V) :
    ∀ d w, IsSemiformula ℒₒᵣ (d+1) p → Stack d (^&x) w →
      abstractFree d x p = p →
      abstractFree d x (subst ℒₒᵣ w p) = p := by
  let P := fun p : V => ∀ d w, IsSemiformula ℒₒᵣ (d+1) p → Stack d (^&x) w →
    abstractFree d x p = p → abstractFree d x (subst ℒₒᵣ w p) = p
  suffices hh : ∀ b : V, ∀ p<b, P p from hh (p+1) p (lt_add_one p)
  apply paInd
  · unfold P; arith_def
  · intro t h; exact (not_lt_of_ge (zero_le t) h).elim
  · intro b ih p hi d w hp hw he
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hb | rfl
    · exact ih p hb d w hp hw he
    rcases (IsSemiformula.case_iff (L:=ℒₒᵣ)).mp hp with ⟨k,R,v,hR,hv,rfl⟩ | ⟨k,R,v,hR,hv,rfl⟩ |
      rfl | rfl | ⟨p₁,q,hp₁,hq,rfl⟩ | ⟨p₁,q,hp₁,hq,rfl⟩ | ⟨p₁,hp₁,rfl⟩ | ⟨p₁,hp₁,rfl⟩
    · rw [abstractFree_rel _ _ hR hv.isUTerm, qqRel_inj] at he
      rw [substs_rel hR hv.isUTerm,
        abstractFree_rel _ _ hR (hw.legal.termSubstVec hv).isUTerm,terms_reabs hw hv he.2.2]
    · rw [abstractFree_nrel _ _ hR hv.isUTerm, qqNRel_inj] at he
      rw [substs_nrel hR hv.isUTerm,
        abstractFree_nrel _ _ hR (hw.legal.termSubstVec hv).isUTerm,terms_reabs hw hv he.2.2]
    · simp [abstractFree_verum]
    · simp [abstractFree_falsum]
    · rw [abstractFree_and _ _ hp₁.isUFormula hq.isUFormula,qqAnd_inj] at he
      rw [substs_and hp₁.isUFormula hq.isUFormula,
        abstractFree_and _ _ (hp₁.subst hw.legal).isUFormula (hq.subst hw.legal).isUFormula,
        ih _ (lt_K!_left p₁ q) _ _ hp₁ hw he.1,ih _ (lt_K!_right p₁ q) _ _ hq hw he.2]
    · rw [abstractFree_or _ _ hp₁.isUFormula hq.isUFormula,qqOr_inj] at he
      rw [substs_or hp₁.isUFormula hq.isUFormula,
        abstractFree_or _ _ (hp₁.subst hw.legal).isUFormula (hq.subst hw.legal).isUFormula,
        ih _ (lt_or_left p₁ q) _ _ hp₁ hw he.1,ih _ (lt_or_right p₁ q) _ _ hq hw he.2]
    · rw [abstractFree_all _ _ hp₁.isUFormula,qqAll_inj] at he
      rw [substs_all hp₁.isUFormula,abstractFree_all _ _ (hp₁.subst hw.legal.qVec).isUFormula,
        ih _ (lt_forall p₁) _ _ hp₁ (hw.qVec (by simp)) he]
    · rw [abstractFree_ex _ _ hp₁.isUFormula,qqEx_inj] at he
      rw [substs_ex hp₁.isUFormula,abstractFree_ex _ _ (hp₁.subst hw.legal.qVec).isUFormula,
        ih _ (lt_exists p₁) _ _ hp₁ (hw.qVec (by simp)) he]

theorem abstractFree_of_fresh_named_open {p x y : V} (hFresh : p≤y)
    (hClosed : Code.Sent (Code.exQ x p)) :
    abstractFree 0 y (encodeFormula (Code.replace x (Code.variableTerm y) p)) =
      abstractFree 0 x (encodeFormula p) := by
  let m := abstractFree 0 x (encodeFormula p)
  have hq : IsFormula ℒₒᵣ (encodeFormula p) := (encode_signed p).1
  have hm : IsSemiformula ℒₒᵣ 1 m := by
    simpa [m] using abstractFree_arity x hq
  have hNeg (q : V) : encodeFormula (Code.neg q) = neg ℒₒᵣ (encodeFormula q) := by
    rw [←(encode_signed q).2.2]
    simp [encodeFormula,encodeComplement,formulaPair_neg]
  have he : encodeFormula (Code.exQ x p) = ^∃ m := by
    unfold Code.exQ
    rw [hNeg,encode_oldAll,hNeg,abstractFree_neg x hq,neg_all hm.isUFormula.neg,
      hm.isUFormula.neg_neg]
  have hs := encodeFormula_closed_shift hClosed
  rw [he,shift_ex hm.isUFormula,qqEx_inj] at hs
  rw [←instantiate_encodeFormula_freshName x y p hFresh]
  exact formula_reabs y 0 _ (by simpa using hm)
    (stack₀ _ (by simp))
    (abstractFree_of_flag hm.isUFormula y 0 (flag_zero_of_shift_eq hm.isUFormula hs))

end
end PropSnd.NumeralRule.WitnessTable
