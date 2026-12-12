import PropSnd.Reflection.NamedNativeTruthChartBranch
import PropSnd.Reflection.NamedNativeTruthShape

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.Hilbert
open PropSnd.NumeralRule.NamedEncode
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem namedOpenPrefix_scope_one (g p x r : V)
    (hp : g ≤ x → Code.replace x r p = p) (hx : x ≠ g) :
    ∀ k ≤ g, (x < k ∨ g ≤ x) →
      Code.replace x r (namedOpenPrefix g p k) = namedOpenPrefix g p k := by
  apply paInd
  · unfold namedOpenPrefix
    arith_def
  · intro _ H
    simp only [namedOpenPrefix_zero]
    exact hp (H.resolve_left (not_lt_of_ge (zero_le x)))
  · intro k ih hk hdisj
    have hkg : k < g := lt_iff_succ_le.mpr hk
    rw [namedOpenPrefix_succ]
    unfold namedBallOpen
    by_cases hxx : k = x
    · simp [hxx]
    have kcase : x < k ∨ g ≤ x := hdisj.elim
      (fun hlt => Or.inl (lt_of_le_of_ne (lt_succ_iff_le.mp hlt) (Ne.symm hxx))) Or.inr
    have hs : Code.replace x r (guardLess (g+1) (Code.variableTerm k) (Code.variableTerm g)) =
        guardLess (g+1) (Code.variableTerm k) (Code.variableTerm g) := by
      by_cases he : g+1 = x
      · simp [guardLess,he]
      · rw [guardLess_subst he]
        simp [hxx,hx.symm]
    rw [sub_allQ,if_neg hxx,sub_imp,hs,ih hkg.le kcase]

theorem oldBoundClosure_scope_one (g p x r : V)
    (hp : g ≤ x → Code.replace x r p = p) :
    Code.replace x r (oldBoundClosure g p) = oldBoundClosure g p := by
  unfold oldBoundClosure
  by_cases h : g=x
  · simp [h]
  · rw [sub_allQ,if_neg h,namedOpenPrefix_scope_one _ _ _ _ hp (Ne.symm h) g le_rfl (lt_or_ge x g)]

open private subFormulaTest from PropSnd.Arithmetic.Legality
theorem guidedBranch_scope (μ : V → V) [Language.DefinableFunction₁ ℒₒᵣ μ]
    {q n g y x : V} (hg : 6 ≤ g) (hm : ∀ i < n, μ i < g)
    (hq : ∀ x, FreeIn x q → ∃ i < n, μ i = x) (hxy : x ≠ y) (r : V) :
    Code.replace x r (guidedBranch μ n y g q) =
      guidedBranch μ n y g q := by
  unfold guidedBranch
  apply oldBoundClosure_scope_one
  intro hx
  rw [sub_imp,guideGuard_scope μ hg hm hx hxy]
  congr 1
  apply subFormulaTest _ _ _
  apply Or.inl
  by_contra hf
  obtain ⟨i,hi,hix⟩ := hq x ((freeIn_iff_zero _ _).mpr hf)
  exact (not_lt_of_ge hx) (hix ▸ hm i hi)

end PropSnd.Reflection
