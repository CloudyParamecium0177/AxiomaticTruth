import PropSnd.Reflection.OldKernelEigenvariable

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Hilbert.Simul PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

open private OddKeys OddKeys.fresh simulNot simulAnd simulOr simulEqn simFormula_def simTerm_def
  from PropSnd.Reflection.OldKernelShift
open private finalBoundEnv_cons from PropSnd.Reflection.FoundationNamedFormulaSourceSubst

/-- Allowed simultaneous-closing keys for the given body complexity. -/
def SafeMatrixKeys (h xs : V) : Prop :=
  ∀ i < len xs, (∃ j, xs.[i] = j*2+1) ∨ h*4 < xs.[i]

theorem safeMatrixKeys_fresh {h xs y : V} (H : SafeMatrixKeys h xs)
    (hy : y % 4 = 0) (hb : y ≤ h*4) : ∀ i < len xs, xs.[i] ≠ y := by
  intro i hi he
  rcases H i hi with ⟨j,hj⟩ | hl
  · have one : OddKeys (xs.[i] ∷ (0:V)) := by
      intro k hk
      have hk' : k < 1 := by simpa using hk
      rw [lt_one_iff_eq_zero.mp hk',nth_adjoin_zero]
      exact ⟨j,hj⟩
    have hne := OddKeys.fresh one hy 0 (by simp)
    exact hne (by simpa using he)
  · exact (not_lt_of_ge hb) (he ▸ hl)

def SameBound (xs ts ys ss n w v : V) : Prop :=
  ∀ i < n, simulTerm ys ss v.[i] = simulTerm xs ts w.[i]

def SameImages (g xs ts ys ss : V) : Prop :=
  ∀ i < g, simulTerm ys ss (Code.variableTerm (i*2+1)) =
    simulTerm xs ts (Code.variableTerm (i*2+1))

private theorem SameBound.push {xs ts ys ss n w v name h : V}
    (H : SameBound xs ts ys ss n w v) (hx : SafeMatrixKeys h xs) (hy : SafeMatrixKeys h ys)
    (hm : name % 4 = 0) (hb : name ≤ h*4) :
    SameBound xs ts ys ss (n+1)
      (Code.variableTerm name ∷ w) (Code.variableTerm name ∷ v) := by
  intro i hi
  rcases zero_or_succ i with rfl | ⟨j,rfl⟩
  · simp only [nth_adjoin_zero,simulTerm]
    rw [simulTerm_var_fresh _ _ _ _ (safeMatrixKeys_fresh hy hm hb),
      simulTerm_var_fresh _ _ _ _ (safeMatrixKeys_fresh hx hm hb)]
  · simpa only [nth_adjoin_succ] using H j (by simpa using hi)


private theorem matrixAll {h xs ts y q : V} (hx : SafeMatrixKeys h xs)
    (hy : y % 4 = 0) (hb : y ≤ h*4) :
    simul xs ts (Code.allQ y q) = Code.allQ y (simul xs ts q) :=
  PropSnd.Hilbert.Simul.simul_allQ_fresh _ _ _ _ _ (safeMatrixKeys_fresh hx hy hb)

private theorem matrixEx {h xs ts y q : V} (hx : SafeMatrixKeys h xs)
    (hy : y % 4 = 0) (hb : y ≤ h*4) :
    simul xs ts (Code.exQ y q) = Code.exQ y (simul xs ts q) := by
  unfold Code.exQ
  rw [simulNot,matrixAll hx hy hb,simulNot]

private theorem matrixGuard {h xs ts t u : V} (hx : SafeMatrixKeys h xs) :
    simul xs ts (guardLess 0 t u) = guardLess 0 (simulTerm xs ts t) (simulTerm xs ts u) := by
  unfold guardLess
  rw [matrixEx hx (by simp) (zero_le _),simulEqn]
  unfold simulTerm
  rw [simulTerm_add,simulTerm_succ,simulTerm_var_fresh _ _ _ _
    (safeMatrixKeys_fresh hx (by simp) (zero_le _))]

set_option maxHeartbeats 2000000 in
private theorem termSame_simul_bound (xs ts ys ss n w v g : V)
    (hw : SameBound xs ts ys ss n w v)
    (him : SameImages g xs ts ys ss) :
    ∀ t : V, IsSemiterm ℒₒᵣ n t → t ≤ g →
      simulTerm ys ss (foundationEnvTerm v t) =
        simulTerm xs ts (foundationEnvTerm w t) := by
  apply paStrong
  · haveI : 𝚺₁-Function₂ (foundationEnvTerm : V → V → V) := foundationEnvTerm_definable
    arith_def
  intro t ih ht hg
  rcases (IsSemiterm.case_iff (L := ℒₒᵣ)).mp ht with
    ⟨i,hi,rfl⟩ | ⟨i,rfl⟩ | ⟨k,f,v,hf,hv,rfl⟩
  · simpa only [foundationEnvTerm_bvar] using hw i hi
  · simpa only [foundationEnvTerm_fvar] using him i ((var_lt_qqFvar i).trans_le hg)
  · rw [foundationEnvTerm_arity hf hv.isUTerm,
      foundationEnvTerm_arity hf hv.isUTerm]
    by_cases hk : k = 0
    · have htwo : Code.ClosedTerm (2 : V) := by
        intro x r
        simpa [Code.succ] using Code.sub_succ x r (0:V)
      by_cases h : f = 0 <;> simp [hk,h,simulTerm,simulTerm_closed,htwo,closed_zero']
    · have hs : k = 2 := by
        rcases LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isFunc_iff_LOR.mp hf with h | h | h | h
        · exact (hk h.1).elim
        · exact (hk h.1).elim
        · exact h.1
        · exact h.1
      have h0 : (0:V) < k := by simp [hs]
      have h1 : (1:V) < k := by simp [hs]
      have hl := nth_lt_qqFunc_of_lt (k := k) (f := f) (hv.lh ▸ h0)
      have hr := nth_lt_qqFunc_of_lt (k := k) (f := f) (hv.lh ▸ h1)
      rw [if_neg hk, if_neg hk]
      have e0 := ih (v.[0]) hl (hv.nth h0) (hl.le.trans hg)
      have e1 := ih (v.[1]) hr (hv.nth h1) (hr.le.trans hg)
      by_cases h : f = 0 <;>
        simp only [h, if_true, if_false, simulTerm,simulTerm_add,simulTerm_mul] at e0 e1 ⊢ <;> rw [e0,e1]

set_option maxHeartbeats 2600000 in
theorem foundationEnvFormula_same_source (xs ts ys ss g h : V)
    (hx : SafeMatrixKeys h xs) (hy : SafeMatrixKeys h ys) (him : SameImages g xs ts ys ss) :
    ∀ p n w v : V, IsSemiformula ℒₒᵣ n p → len w = n → len v = n →
      FinalBoundEnv n w → FinalBoundEnv n v → SameBound xs ts ys ss n w v → p ≤ g → formulaComplexity ℒₒᵣ p ≤ h →
      simul ys ss (foundationEnvFormula v p) =
        simul xs ts (foundationEnvFormula w p) := by
  apply paStrong
  · haveI : 𝚺₁-Function₂ (foundationEnvFormula : V → V → V) := foundationEnvFormula_definable
    unfold SameBound FinalBoundEnv
    arith_def
  intro p ih n w v hp hw hv hws hvs hiw hg hheight
  rcases (IsSemiformula.case_iff (L := ℒₒᵣ)).mp hp with
    (⟨k,R,a,hR,ha,rfl⟩ | ⟨k,R,a,hR,ha,rfl⟩ | rfl | rfl |
     ⟨b,c,hb,hc,rfl⟩ | ⟨b,c,hb,hc,rfl⟩ | ⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩)
  · rw [foundationEnvFormula_rel _ hR ha.isUTerm,
        foundationEnvFormula_rel _ hR ha.isUTerm]
    have hs : k = 2 := (LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isRel_iff_LOR.mp hR).elim And.left And.left
    have h0 : (0:V) < k := by simp [hs]
    have h1 : (1:V) < k := by simp [hs]
    have e0 := termSame_simul_bound xs ts ys ss n w v g hiw him _ (ha.nth h0)
      ((nth_lt_qqRel_of_lt (k := k) (r := R) (ha.lh ▸ h0)).le.trans hg)
    have e1 := termSame_simul_bound xs ts ys ss n w v g hiw him _ (ha.nth h1)
      ((nth_lt_qqRel_of_lt (k := k) (r := R) (ha.lh ▸ h1)).le.trans hg)
    by_cases h : R = 0 <;> simp [h,simulEqn,matrixGuard hx,matrixGuard hy,e0,e1]
  · rw [foundationEnvFormula_nrel _ hR ha.isUTerm,
        foundationEnvFormula_nrel _ hR ha.isUTerm,simulNot,simulNot]
    have hs : k = 2 := (LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isRel_iff_LOR.mp hR).elim And.left And.left
    have h0 : (0:V) < k := by simp [hs]
    have h1 : (1:V) < k := by simp [hs]
    have e0 := termSame_simul_bound xs ts ys ss n w v g hiw him _ (ha.nth h0)
      ((nth_lt_qqNRel_of_lt (k := k) (r := R) (ha.lh ▸ h0)).le.trans hg)
    have e1 := termSame_simul_bound xs ts ys ss n w v g hiw him _ (ha.nth h1)
      ((nth_lt_qqNRel_of_lt (k := k) (r := R) (ha.lh ▸ h1)).le.trans hg)
    by_cases h : R = 0 <;> simp [h,simulEqn,matrixGuard hx,matrixGuard hy,e0,e1]
  · simp [simulEqn,simulTerm,simulTerm_closed,closed_zero']
  · simp [simulNot,simulEqn,simulTerm,simulTerm_closed,closed_zero']
  · rw [formulaComplexity_and hb.isUFormula hc.isUFormula] at hheight
    rw [foundationEnvFormula_and _ hb.isUFormula hc.isUFormula,
      foundationEnvFormula_and _ hb.isUFormula hc.isUFormula,simulAnd,simulAnd,
      ih _ (lt_K!_left b c) n w v hb hw hv hws hvs hiw ((lt_K!_left b c).le.trans hg)
        ((le_max_left _ _).trans (le_self_add.trans hheight)),
      ih _ (lt_K!_right b c) n w v hc hw hv hws hvs hiw ((lt_K!_right b c).le.trans hg)
        ((le_max_right _ _).trans (le_self_add.trans hheight))]
  · rw [formulaComplexity_or hb.isUFormula hc.isUFormula] at hheight
    rw [foundationEnvFormula_or _ hb.isUFormula hc.isUFormula,
      foundationEnvFormula_or _ hb.isUFormula hc.isUFormula,simulOr,simulOr,
      ih _ (lt_or_left b c) n w v hb hw hv hws hvs hiw ((lt_or_left b c).le.trans hg)
        ((le_max_left _ _).trans (le_self_add.trans hheight)),
      ih _ (lt_or_right b c) n w v hc hw hv hws hvs hiw ((lt_or_right b c).le.trans hg)
        ((le_max_right _ _).trans (le_self_add.trans hheight))]
  · rw [formulaComplexity_all hb.isUFormula] at hheight
    have hbnd : foundationEnvBinder b ≤ h*4 :=
      mul_le_mul_of_nonneg_right hheight (zero_le _)
    rw [foundationEnvFormula_all _ hb.isUFormula,foundationEnvFormula_all _ hb.isUFormula,
      foundationEnvFormula_rename_final hb hv
        (fun i hi => hvs i hi _ _ (foundationEnvTemp_mod _)),
      foundationEnvFormula_rename_final hb hw
        (fun i hi => hws i hi _ _ (foundationEnvTemp_mod _)),
      matrixAll hy (foundationEnvBinder_mod b) hbnd,
      matrixAll hx (foundationEnvBinder_mod b) hbnd]
    rw [ih b (by simp) (n+1) _ _ hb
      (by simp [hw]) (by simp [hv]) (finalBoundEnv_cons hws) (finalBoundEnv_cons hvs)
      (SameBound.push hiw hx hy (foundationEnvBinder_mod b) hbnd)
      ((show b < (^∀ b : V) by simp).le.trans hg)
      (le_self_add.trans hheight)]

  · rw [formulaComplexity_ex hb.isUFormula] at hheight
    have hbnd : foundationEnvBinder b ≤ h*4 :=
      mul_le_mul_of_nonneg_right hheight (zero_le _)
    rw [foundationEnvFormula_ex _ hb.isUFormula,foundationEnvFormula_ex _ hb.isUFormula,
      foundationEnvFormula_rename_final hb hv
        (fun i hi => hvs i hi _ _ (foundationEnvTemp_mod _)),
      foundationEnvFormula_rename_final hb hw
        (fun i hi => hws i hi _ _ (foundationEnvTemp_mod _)),
      matrixEx hy (foundationEnvBinder_mod b) hbnd,
      matrixEx hx (foundationEnvBinder_mod b) hbnd]
    rw [ih b (by simp) (n+1) _ _ hb
      (by simp [hw]) (by simp [hv]) (finalBoundEnv_cons hws) (finalBoundEnv_cons hvs)
      (SameBound.push hiw hx hy (foundationEnvBinder_mod b) hbnd)
      ((show b < (^∃ b : V) by simp).le.trans hg)
      (le_self_add.trans hheight)]

end PropSnd.Reflection
