import PropSnd.NumeralRule.NamedTermInstantiate
import PropSnd.Definability.SuccessorNumeralCompat

namespace PropSnd.NumeralRule.NamedEncode
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic NativeAbstraction PropSnd.Definability
open scoped LO.FirstOrder.Arithmetic
set_option maxHeartbeats 1500000
noncomputable section
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Preserve bound slots and instantiate precisely the one slot indicating
the free name abstracted at this depth. -/
structure Stack (d r w : V) : Prop where
  legal : IsSemitermVec ℒₒᵣ (d+1) d w
  keep : ∀ i < d, w.[i] = ^#i
  value : w.[d] = r

/-- Right side stack has one extra bound slot (the one to be preserved,
corresponding to a distinct syntactic binder). -/
theorem Stack.qVec {d r w : V} (hw : Stack d r w) (hr : termBShift ℒₒᵣ r = r) : Stack (d+1) r (qVec ℒₒᵣ w) := by
  refine ⟨hw.legal.qVec, ?_,?_⟩
  · intro i hi
    rcases zero_or_succ i with rfl | ⟨i,rfl⟩
    · simp [Bootstrapping.qVec]
    · have hd : i < d := by simpa using hi
      unfold Bootstrapping.qVec
      rw [nth_adjoin_succ, ←hw.legal.isUTerm.1, nth_termBShiftVec (k:=d+1) hw.legal.isUTerm (hd.trans (lt_add_one d)),
        hw.keep i hd,termBShift_bvar (L:=ℒₒᵣ)]
  · unfold Bootstrapping.qVec
    rw [nth_adjoin_succ, ←hw.legal.isUTerm.1, nth_termBShiftVec (k:=d+1) hw.legal.isUTerm (lt_add_one d), hw.value,
      hr]

theorem stack₀ (r : V) (hr : IsSemiterm ℒₒᵣ 0 r) : Stack 0 r (?[r]) := by
  refine ⟨?_,?_ ,?_⟩
  · simpa using hr
  · intro i hi; exact (not_lt_of_ge (zero_le i) hi).elim
  · simp

private theorem absDef (d x : V) {f : (Fin 1 → V) → V}
    (hf : 𝚺₁.DefinableFunction f) : 𝚺₁.DefinableFunction (fun v => absTerm d x (f v)) :=
  HierarchySymbol.DefinableFunction₃.comp (F := absTerm) (hF := absTerm_definable)
    (HierarchySymbol.DefinableFunction.const d) (HierarchySymbol.DefinableFunction.const x) hf

private theorem substDef (w : V) {f : (Fin 1 → V) → V}
    (hf : 𝚺₁.DefinableFunction f) : 𝚺₁.DefinableFunction (fun v => termSubst ℒₒᵣ w (f v)) :=
  HierarchySymbol.DefinableFunction₂.comp (F := termSubst ℒₒᵣ)
    (HierarchySymbol.DefinableFunction.const w) hf

omit [V ⊧ₘ* 𝗣𝗔] in
private theorem varDef : 𝚺₁.DefinableFunction (fun v : Fin 1 → V => v 0) :=
  HierarchySymbol.DefinableFunction.var (0 : Fin 1)

/-- Separate lemma for the quantified descent. Both old free names can
be present in the internal source term. Their identity determines the
literal scope behaviour. -/
theorem swapStackTerm {d r w u t : V} (x y : V) (hw : Stack d r w) (hu : Stack (d+1) r u)
    (hr : absTerm d y r = r) (ht : IsSemiterm ℒₒᵣ d t) :
    termSubst ℒₒᵣ u (absTerm (d+1) x (absTerm d y t)) =
      if x=y then absTerm d y t else absTerm d y (termSubst ℒₒᵣ w (absTerm d x t)) := by
  by_cases he : x=y
  · subst x
    simp only [if_true]
    apply IsSemiterm.induction (L:=ℒₒᵣ) 𝚺 ?_ ?_ ?_ ?_ _ ht
    · exact HierarchySymbol.DefinableRel.comp (Γ := 𝚺) (m := 0) (P := Eq)
        HierarchySymbol.DefinableRel.eq (substDef u (absDef (d+1) y (absDef d y varDef)))
        (absDef d y varDef)
    · intro z hz; simp [hu.keep z (hz.trans (lt_add_one d))]
    · intro z
      by_cases h : z=y
      · subst z; simp [hu.keep d (lt_add_one d)]
      · simp [h]
    · intro k f v hf hv ih
      have h₁ := (absTerms_arity y hv).isUTerm
      have h₂ := (absTerms_arity y (absTerms_arity y hv)).isUTerm
      rw [absTerm_func d y hf hv.isUTerm,absTerm_func (d+1) y hf h₁,termSubst_func hf h₂]
      congr 1
      apply nth_ext' k (len_termSubstVec h₂) (absTerms_len d y hv.isUTerm)
      intro i hi
      rw [nth_termSubstVec h₂ hi,absTerms_nth _ _ h₁ hi,absTerms_nth _ _ hv.isUTerm hi]
      exact ih i hi
  · simp only [he,if_false]
    apply IsSemiterm.induction (L:=ℒₒᵣ) 𝚺 ?_ ?_ ?_ ?_ _ ht
    · exact HierarchySymbol.DefinableRel.comp (Γ := 𝚺) (m := 0) (P := Eq)
        HierarchySymbol.DefinableRel.eq (substDef u (absDef (d+1) x (absDef d y varDef)))
        (absDef d y (substDef w (absDef d x varDef)))
    · intro z hz; simp [hw.keep z hz,hu.keep z (hz.trans (lt_add_one d))]
    · intro z
      by_cases hx : z=x <;> by_cases hy : z=y
      · exact (he (hx.symm.trans hy)).elim
      · simp [hx,he,hu.value,hw.value,hr]
      · simp [hy,Ne.symm he,hu.keep d (lt_add_one d)]
      · simp [hx,hy]
    · intro k f v hf hv ih
      have h₁ := (absTerms_arity y hv).isUTerm
      have h₂ := (absTerms_arity x (absTerms_arity y hv)).isUTerm
      have h₃ := absTerms_arity x hv
      have h₄ := (hw.legal.termSubstVec h₃).isUTerm
      rw [absTerm_func d y hf hv.isUTerm,absTerm_func (d+1) x hf h₁,termSubst_func hf h₂,
        absTerm_func d x hf hv.isUTerm,termSubst_func hf h₃.isUTerm,absTerm_func d y hf h₄]
      congr 1
      apply nth_ext' k (len_termSubstVec h₂) (absTerms_len d y h₄)
      intro i hi
      rw [nth_termSubstVec h₂ hi,absTerms_nth _ _ h₁ hi,absTerms_nth _ _ hv.isUTerm hi,
        absTerms_nth _ _ h₄ hi,nth_termSubstVec h₃.isUTerm hi,absTerms_nth _ _ hv.isUTerm hi]
      exact ih i hi

theorem swapStackTerms {d r w u v k : V} (x y : V) (hw : Stack d r w) (hu : Stack (d+1) r u)
    (hr : absTerm d y r = r) (hv : IsSemitermVec ℒₒᵣ k d v) :
    termSubstVec ℒₒᵣ k u (absTerms (d+1) x k (absTerms d y k v)) =
      if x=y then absTerms d y k v else absTerms d y k (termSubstVec ℒₒᵣ k w (absTerms d x k v)) := by
  have l₁ := (absTerms_arity y hv).isUTerm
  have l₂ := (absTerms_arity x (absTerms_arity y hv)).isUTerm
  by_cases he : x=y
  · simp only [he,if_true]
    apply nth_ext' k (len_termSubstVec (L:=ℒₒᵣ) (by simpa only [he] using l₂)) (absTerms_len d y hv.isUTerm)
    intro i hi
    rw [nth_termSubstVec (L:=ℒₒᵣ) (by simpa only [he] using l₂) hi,absTerms_nth _ _ l₁ hi,
      absTerms_nth _ _ hv.isUTerm hi]
    simpa [he] using swapStackTerm x y hw hu hr (hv.nth hi)
  · have r₁ := absTerms_arity x hv
    have r₂ := (hw.legal.termSubstVec r₁).isUTerm
    simp only [he,if_false]
    apply nth_ext' k (len_termSubstVec l₂) (absTerms_len d y r₂)
    intro i hi
    rw [nth_termSubstVec l₂ hi,absTerms_nth _ _ l₁ hi,
      absTerms_nth _ _ hv.isUTerm hi,absTerms_nth _ _ r₂ hi,
      nth_termSubstVec r₁.isUTerm hi,absTerms_nth _ _ hv.isUTerm hi]
    simpa [he] using swapStackTerm x y hw hu hr (hv.nth hi)

end
end PropSnd.NumeralRule.NamedEncode
