import PropSnd.Reflection.NamedNativeTruthQuantStep

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.Hilbert
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1000000

theorem namedOpenPrefix_sub_guide {g y : V} (hgy : g < y) (p r : V) :
    ∀ k ≤ g, Code.replace y r (namedOpenPrefix g p k) =
      namedOpenPrefix g (Code.replace y r p) k := by
  apply paInd
  · unfold namedOpenPrefix
    arith_def
  · simp
  · intro k ih hk
    have hgk : k < g := lt_iff_succ_le.mpr hk
    have hky : k ≠ y := (hgk.trans hgy).ne
    have hg : g ≠ y := hgy.ne
    have hs : Code.replace y r (guardLess (g+1) (Code.variableTerm k) (Code.variableTerm g)) =
        guardLess (g+1) (Code.variableTerm k) (Code.variableTerm g) := by
      by_cases h : g+1 = y
      · simp [guardLess,h]
      · rw [guardLess_subst h]
        simp [hky,hg]
    rw [namedOpenPrefix_succ,namedOpenPrefix_succ]
    unfold namedBallOpen
    rw [sub_allQ,if_neg hky,sub_imp,hs,ih hgk.le]

theorem oldBoundClosure_sub_guide {g y : V} (hgy : g < y) (p r : V) :
    Code.replace y r (oldBoundClosure g p) =
      oldBoundClosure g (Code.replace y r p) := by
  unfold oldBoundClosure
  rw [sub_allQ,if_neg hgy.ne,namedOpenPrefix_sub_guide hgy _ _ _ le_rfl]

private theorem tval_num_chart (env a : V) : tvalE env (Code.num a) = a := by
  induction a using paInd
  · unfold Code.num Code.shift
    arith_def
  case z => simp [Code.num]
  case step a ih =>
    rw [show Code.num (a+1) = Code.succ (Code.num a) from Code.shift_succ a _,
      tvalE_succ,ih]

private theorem dx_num_chart {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    (y a p e : V) :
    Dx (Dof T) (Code.replace y (Code.num a) p) e ↔
      Dx (Dof T) p (concat e ⟪y,a⟫) := by
  have hs : SubstSafe (Code.num a) p := fun x hx => (hx (Code.num_closed a x 0)).elim
  rw [dx_captureSafe_subst cl ind hs,tval_num_chart]

open private dx_closed from PropSnd.Reflection.GlobalNamedFixedChart
open private subFormulaTest from PropSnd.Arithmetic.Legality
/-- A single free guide survives the bounded quantifier block, without
entering either its value slots or its auxiliary bound variable. -/
theorem oldBoundClosure_openGuide {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    {g y p : V} (hgy : g < y) (hp : ∀ x r, g ≤ x → x ≠ y → Code.replace x r p = p) (e : V) :
    Dx (Dof T) (oldBoundClosure g p) e ↔
      ∀ w, len w = g → Dx (Dof T) p (concat (namedEnv g w) ⟪y,lookupE e y⟫) := by
  let a := lookupE e y
  have hs : ∀ x r, g ≤ x →
      Code.replace x r (Code.replace y (Code.num a) p) = Code.replace y (Code.num a) p := by
    intro x r hx
    apply subFormulaTest _ _ _
    apply Or.inl
    by_cases he : x = y
    · subst x
      rw [compose_formula, Code.num_closed]
    · rw [commute_formula he (by simp) (Code.num_closed a x 0),hp x 0 hx he]
  have hA : Dx (Dof T) (Code.replace y (Code.num a) (oldBoundClosure g p)) e ↔
      Dx (Dof T) (oldBoundClosure g p) e := by
    rw [dx_num_chart cl ind]
    apply Dx_congr (Dof T)
    intro z _
    rw [lookupE_concat]
    split
    · rename_i eq
      simp [a,eq]
    · rfl
  rw [← hA,oldBoundClosure_sub_guide hgy,dx_closed (oldBoundClosure_sent _ _ hs),
    oldBoundClosure_valuations cl ind g _ hs]
  exact forall_congr' fun w => imp_congr_right fun _ => dx_num_chart cl ind y a p _

end PropSnd.Reflection
