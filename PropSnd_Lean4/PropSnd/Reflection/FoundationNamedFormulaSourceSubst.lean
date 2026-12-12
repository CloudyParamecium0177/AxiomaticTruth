import PropSnd.Reflection.FoundationNamedFormulaFinal

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Decode a source term shifted under an added de Bruijn binder. -/
theorem foundationEnvTerm_bShift {n t dst a : V}
    (ht : IsSemiterm ℒₒᵣ n t) :
    foundationEnvTerm (a ∷ dst) (termBShift ℒₒᵣ t) = foundationEnvTerm dst t := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · exact HierarchySymbol.DefinableRel.comp (Γ := 𝚺) (m := 0) (k := 1) (P := Eq) HierarchySymbol.DefinableRel.eq
      (HierarchySymbol.DefinableFunction₂.comp (F := (foundationEnvTerm : V → V → V)) (hF := foundationEnvTerm_definable)
        (HierarchySymbol.DefinableFunction.const (a ∷ dst))
        (HierarchySymbol.DefinableFunction₁.comp (F := (termBShift (V := V) ℒₒᵣ))
          (HierarchySymbol.DefinableFunction.var (0 : Fin 1))))
      (HierarchySymbol.DefinableFunction₂.comp (F := (foundationEnvTerm : V → V → V)) (hF := foundationEnvTerm_definable)
        (HierarchySymbol.DefinableFunction.const dst) (HierarchySymbol.DefinableFunction.var (0 : Fin 1)))
  · intro i hi
    simp only [termBShift_bvar, foundationEnvTerm_bvar, nth_adjoin_succ]
  · intro i
    simp only [termBShift_fvar, foundationEnvTerm_fvar]
  · intro k f v hf hv ih
    rw [termBShift_func hf hv.isUTerm, foundationEnvTerm_arity hf hv.termBShiftVec.isUTerm,
      foundationEnvTerm_arity hf hv.isUTerm]
    by_cases hk : k = 0
    · simp only [hk, if_pos]
    · have hsize : k = 2 := by
        rcases LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isFunc_iff_LOR.mp hf with h | h | h | h
        · exact (hk h.1).elim
        · exact (hk h.1).elim
        · exact h.1
        · exact h.1
      have h0 : (0 : V) < k := by simp [hsize]
      have h1 : (1 : V) < k := by simp [hsize]
      rw [if_neg hk, if_neg hk, nth_termBShiftVec hv.isUTerm h0, nth_termBShiftVec hv.isUTerm h1, ih 0 h0, ih 1 h1]

/-- The supplied named bound environment has no temporary-name occurrences. -/
def FinalBoundEnv (n w : V) : Prop :=
  ∀ i < n, ∀ x r, x % 4 = 2 → Code.replaceTerm x r w.[i] = w.[i]

private theorem finalBoundEnv_cons {n w p : V} (h : FinalBoundEnv n w) :
    FinalBoundEnv (n+1) (Code.variableTerm (foundationEnvBinder p) ∷ w) := by
  intro i hi x r hx
  rcases zero_or_succ i with rfl | ⟨j,rfl⟩
  · have hne : foundationEnvBinder p ≠ x := by
      intro he
      rw [← he, foundationEnvBinder_mod] at hx
      exact (by simp : (0:V) ≠ 2) hx
    simp [hne]
  · simp only [nth_adjoin_succ]
    exact h j (by simpa using hi) x r hx

private theorem atomSubst {n m k R a w src dst : V}
    (hR : (ℒₒᵣ).IsRel k R) (ha : IsSemitermVec ℒₒᵣ k n a)
    (hw : IsSemitermVec ℒₒᵣ n m w)
    (he : ∀ i < n, foundationEnvTerm dst w.[i] = src.[i]) :
    ∀ i < 2, foundationEnvTerm dst (termSubstVec ℒₒᵣ k w a).[i] =
      foundationEnvTerm src a.[i] := by
  have hk : k = 2 := (LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isRel_iff_LOR.mp hR).elim And.left And.left
  intro i hi
  rw [nth_termSubstVec ha.isUTerm (hk ▸ hi)]
  exact foundationEnvTerm_subst (ha.nth (hk ▸ hi)) hw he

set_option maxHeartbeats 2400000 in
/-- Literal compatibility of the Foundation formula decoder with internal
simultaneous substitution for its de Bruijn bound variables. -/
theorem foundationEnvFormula_sourceSubst :
    ∀ p n m src dst w : V, IsSemiformula ℒₒᵣ n p → IsSemitermVec ℒₒᵣ n m w →
    len src = n → len dst = m → FinalBoundEnv n src → FinalBoundEnv m dst →
    (∀ i < n, foundationEnvTerm dst w.[i] = src.[i]) →
    foundationEnvFormula dst (subst ℒₒᵣ w p) = foundationEnvFormula src p := by
  apply paStrong
  · unfold FinalBoundEnv
    arith_def
  intro p ih n m src dst w hp hw hs hd hsrc hdst he
  have pushEquiv (b : V) : ∀ i < n+1, foundationEnvTerm (Code.variableTerm (foundationEnvBinder b) ∷ dst)
      (qVec ℒₒᵣ w).[i] = (Code.variableTerm (foundationEnvBinder b) ∷ src).[i] := by
    intro i hi
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · simp [qVec]
    · simp only [qVec,nth_adjoin_succ,hw.lh]
      rw [nth_termBShiftVec hw.isUTerm (by simpa using hi)]
      rw [foundationEnvTerm_bShift (hw.nth (by simpa using hi))]
      exact he j (by simpa using hi)
  have ren {n p w : V} (hp : IsSemiformula ℒₒᵣ (n+1) p)
      (hl : len w = n) (hf : FinalBoundEnv n w) :=
    foundationEnvFormula_rename_final hp hl
      (fun i hi => hf i hi _ _ (foundationEnvTemp_mod w))
  rcases (IsSemiformula.case_iff (L := ℒₒᵣ)).mp hp with
    (⟨k,R,a,hR,ha,rfl⟩ | ⟨k,R,a,hR,ha,rfl⟩ | rfl | rfl |
     ⟨b,c,hb,hc,rfl⟩ | ⟨b,c,hb,hc,rfl⟩ | ⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩)
  · rw [substs_rel hR ha.isUTerm,
      foundationEnvFormula_rel _ hR (hw.termSubstVec ha).isUTerm,
      foundationEnvFormula_rel _ hR ha.isUTerm]
    rw [atomSubst hR ha hw he 0 (by simp), atomSubst hR ha hw he 1 (by simp)]
  · rw [substs_nrel hR ha.isUTerm,
      foundationEnvFormula_nrel _ hR (hw.termSubstVec ha).isUTerm,
      foundationEnvFormula_nrel _ hR ha.isUTerm]
    rw [atomSubst hR ha hw he 0 (by simp), atomSubst hR ha hw he 1 (by simp)]
  · simp
  · simp
  · rw [substs_and hb.isUFormula hc.isUFormula,
      foundationEnvFormula_and _ (hb.subst hw).isUFormula (hc.subst hw).isUFormula,
      foundationEnvFormula_and _ hb.isUFormula hc.isUFormula,
      ih _ (by simp) n m src dst w hb hw hs hd hsrc hdst he,
      ih _ (by simp) n m src dst w hc hw hs hd hsrc hdst he]
  · rw [substs_or hb.isUFormula hc.isUFormula,
      foundationEnvFormula_or _ (hb.subst hw).isUFormula (hc.subst hw).isUFormula,
      foundationEnvFormula_or _ hb.isUFormula hc.isUFormula,
      ih _ (by simp) n m src dst w hb hw hs hd hsrc hdst he,
      ih _ (by simp) n m src dst w hc hw hs hd hsrc hdst he]
  · rw [substs_all hb.isUFormula, foundationEnvFormula_all _ (hb.subst hw.qVec).isUFormula,
      foundationEnvFormula_all _ hb.isUFormula, ren (hb.subst hw.qVec) hd hdst, ren hb hs hsrc]
    have hbn : foundationEnvBinder (subst ℒₒᵣ (qVec ℒₒᵣ w) b) = foundationEnvBinder b := by
      simp only [foundationEnvBinder,fomulaComplexity_substs hb hw.qVec]
    rw [hbn, ih _ (by simp) (n+1) (m+1) _ _
      (qVec ℒₒᵣ w) hb hw.qVec
      (by simp [hs]) (by simp [hd]) (finalBoundEnv_cons hsrc) (finalBoundEnv_cons hdst) (pushEquiv b)]
  · rw [substs_ex hb.isUFormula, foundationEnvFormula_ex _ (hb.subst hw.qVec).isUFormula,
      foundationEnvFormula_ex _ hb.isUFormula, ren (hb.subst hw.qVec) hd hdst, ren hb hs hsrc]
    have hbn : foundationEnvBinder (subst ℒₒᵣ (qVec ℒₒᵣ w) b) = foundationEnvBinder b := by
      simp only [foundationEnvBinder,fomulaComplexity_substs hb hw.qVec]
    rw [hbn, ih _ (by simp) (n+1) (m+1) _ _
      (qVec ℒₒᵣ w) hb hw.qVec
      (by simp [hs]) (by simp [hd]) (finalBoundEnv_cons hsrc) (finalBoundEnv_cons hdst) (pushEquiv b)]

/-- A one-variable Foundation matrix instance decodes exactly by using
the decoded source term as the sole named bound entry. -/
theorem foundationEnvFormula_sourceSubsts1 {p t m dst : V}
    (hp : IsSemiformula ℒₒᵣ 1 p) (ht : IsSemiterm ℒₒᵣ m t)
    (hd : len dst = m) (hstable : FinalBoundEnv m dst)
    (htstable : ∀ x r : V, x % 4 = 2 →
      Code.replaceTerm x r (foundationEnvTerm dst t) = foundationEnvTerm dst t) :
    foundationEnvFormula dst (substs1 ℒₒᵣ t p) =
      foundationEnvFormula (foundationEnvTerm dst t ∷ 0) p := by
  unfold substs1
  refine foundationEnvFormula_sourceSubst p 1 m _ dst _ hp (by simp [ht])
    (by simp) hd ?_ hstable ?_
  · intro i hi x r hx
    rw [lt_one_iff_eq_zero.mp hi]
    simpa using htstable x r hx
  · intro i hi
    rw [lt_one_iff_eq_zero.mp hi]
    simp

end PropSnd.Reflection
