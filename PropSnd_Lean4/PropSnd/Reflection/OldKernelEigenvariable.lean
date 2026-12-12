import PropSnd.Reflection.OldKernelShift
import PropSnd.Reflection.FoundationNamedFormulaFresh

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Hilbert.Simul PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

open private OddKeys OddKeys.fresh ShiftImages simulNot simulAnd simulOr simulAll simulEx simulEqn simulGuard
  oddNames_keys oddSimul_hit vectorValTable
  vectorValTable_len vectorValTable_nth vectorClose_eq simFormula_def simTerm_def
  from PropSnd.Reflection.OldKernelShift
open private oddNames oddNames_len oddNames_nth odd_distinct from PropSnd.Reflection.FoundationOddEnvironment
open private finalBoundEnv_cons from PropSnd.Reflection.FoundationNamedFormulaSourceSubst

private def ShiftBound (xs ts ys ss n w v : V) : Prop :=
  ∀ i < n, simulTerm ys ss v.[i] = simulTerm xs ts w.[i]

private theorem ShiftBound.push {xs ts ys ss n w v name : V}
    (h : ShiftBound xs ts ys ss n w v) (hx : OddKeys xs) (hy : OddKeys ys)
    (hm : name % 4 = 0) :
    ShiftBound xs ts ys ss (n+1)
      (Code.variableTerm name ∷ w) (Code.variableTerm name ∷ v) := by
  intro i hi
  rcases zero_or_succ i with rfl | ⟨j,rfl⟩
  · simp only [nth_adjoin_zero,simulTerm]
    rw [simulTerm_var_fresh _ _ _ _ (OddKeys.fresh hy hm),
      simulTerm_var_fresh _ _ _ _ (OddKeys.fresh hx hm)]
  · simpa only [nth_adjoin_succ] using h j (by simpa using hi)

set_option maxHeartbeats 2000000 in
private theorem termShift_simul_bound (xs ts ys ss n w v g : V)
    (hw : ShiftBound xs ts ys ss n w v)
    (him : ShiftImages g xs ts ys ss) :
    ∀ t : V, IsSemiterm ℒₒᵣ n t → t ≤ g →
      simulTerm ys ss (foundationEnvTerm v (termShift ℒₒᵣ t)) =
        simulTerm xs ts (foundationEnvTerm w t) := by
  apply paStrong
  · haveI : 𝚺₁-Function₂ (foundationEnvTerm : V → V → V) := foundationEnvTerm_definable
    haveI : 𝚺₁-Function₁ (termShift (V := V) ℒₒᵣ) := termShift.definable
    arith_def
  intro t ih ht hg
  rcases (IsSemiterm.case_iff (L := ℒₒᵣ)).mp ht with
    ⟨i,hi,rfl⟩ | ⟨i,rfl⟩ | ⟨k,f,v,hf,hv,rfl⟩
  · simpa only [termShift_bvar,foundationEnvTerm_bvar] using hw i hi
  · simpa only [termShift_fvar,foundationEnvTerm_fvar] using him i ((var_lt_qqFvar i).trans_le hg)
  · rw [termShift_func hf hv.isUTerm,foundationEnvTerm_arity hf hv.termShiftVec.isUTerm,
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
      rw [if_neg hk, if_neg hk, nth_termShiftVec hv.isUTerm h0, nth_termShiftVec hv.isUTerm h1]
      have e0 := ih (v.[0]) hl (hv.nth h0) (hl.le.trans hg)
      have e1 := ih (v.[1]) hr (hv.nth h1) (hr.le.trans hg)
      by_cases h : f = 0 <;>
        simp only [h, if_true, if_false, simulTerm,simulTerm_add,simulTerm_mul] at e0 e1 ⊢ <;> rw [e0,e1]

set_option maxHeartbeats 2600000 in
private theorem formulaShift_simul_bound (xs ts ys ss g : V)
    (hx : OddKeys xs) (hy : OddKeys ys) (him : ShiftImages g xs ts ys ss) :
    ∀ p n w v : V, IsSemiformula ℒₒᵣ n p → len w = n → len v = n →
      FinalBoundEnv n w → FinalBoundEnv n v → ShiftBound xs ts ys ss n w v → p ≤ g →
      simul ys ss (foundationEnvFormula v (Bootstrapping.shift ℒₒᵣ p)) =
        simul xs ts (foundationEnvFormula w p) := by
  apply paStrong
  · haveI : 𝚺₁-Function₂ (foundationEnvFormula : V → V → V) := foundationEnvFormula_definable
    haveI : 𝚺₁-Function₁ (Bootstrapping.shift (V := V) ℒₒᵣ) := shift.definable
    unfold ShiftBound FinalBoundEnv
    arith_def
  intro p ih n w v hp hw hv hws hvs hiw hg
  rcases (IsSemiformula.case_iff (L := ℒₒᵣ)).mp hp with
    (⟨k,R,a,hR,ha,rfl⟩ | ⟨k,R,a,hR,ha,rfl⟩ | rfl | rfl |
     ⟨b,c,hb,hc,rfl⟩ | ⟨b,c,hb,hc,rfl⟩ | ⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩)
  · rw [shift_rel hR ha.isUTerm,foundationEnvFormula_rel _ hR ha.termShiftVec.isUTerm,
        foundationEnvFormula_rel _ hR ha.isUTerm]
    have hs : k = 2 := (LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isRel_iff_LOR.mp hR).elim And.left And.left
    have h0 : (0:V) < k := by simp [hs]
    have h1 : (1:V) < k := by simp [hs]
    rw [nth_termShiftVec ha.isUTerm h0,nth_termShiftVec ha.isUTerm h1]
    have e0 := termShift_simul_bound xs ts ys ss n w v g hiw him _ (ha.nth h0)
      ((nth_lt_qqRel_of_lt (k := k) (r := R) (ha.lh ▸ h0)).le.trans hg)
    have e1 := termShift_simul_bound xs ts ys ss n w v g hiw him _ (ha.nth h1)
      ((nth_lt_qqRel_of_lt (k := k) (r := R) (ha.lh ▸ h1)).le.trans hg)
    by_cases h : R = 0 <;> simp [h,simulEqn,simulGuard hx,simulGuard hy,e0,e1]
  · rw [shift_nrel hR ha.isUTerm,foundationEnvFormula_nrel _ hR ha.termShiftVec.isUTerm,
        foundationEnvFormula_nrel _ hR ha.isUTerm,simulNot,simulNot]
    have hs : k = 2 := (LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isRel_iff_LOR.mp hR).elim And.left And.left
    have h0 : (0:V) < k := by simp [hs]
    have h1 : (1:V) < k := by simp [hs]
    rw [nth_termShiftVec ha.isUTerm h0,nth_termShiftVec ha.isUTerm h1]
    have e0 := termShift_simul_bound xs ts ys ss n w v g hiw him _ (ha.nth h0)
      ((nth_lt_qqNRel_of_lt (k := k) (r := R) (ha.lh ▸ h0)).le.trans hg)
    have e1 := termShift_simul_bound xs ts ys ss n w v g hiw him _ (ha.nth h1)
      ((nth_lt_qqNRel_of_lt (k := k) (r := R) (ha.lh ▸ h1)).le.trans hg)
    by_cases h : R = 0 <;> simp [h,simulEqn,simulGuard hx,simulGuard hy,e0,e1]
  · simp [simulEqn,simulTerm,simulTerm_closed,closed_zero']
  · simp [simulNot,simulEqn,simulTerm,simulTerm_closed,closed_zero']
  · rw [shift_and hb.isUFormula hc.isUFormula,
      foundationEnvFormula_and _ hb.shift.isUFormula hc.shift.isUFormula,
      foundationEnvFormula_and _ hb.isUFormula hc.isUFormula,simulAnd,simulAnd,
      ih _ (lt_K!_left b c) n w v hb hw hv hws hvs hiw ((lt_K!_left b c).le.trans hg),
      ih _ (lt_K!_right b c) n w v hc hw hv hws hvs hiw ((lt_K!_right b c).le.trans hg)]
  · rw [shift_or hb.isUFormula hc.isUFormula,
      foundationEnvFormula_or _ hb.shift.isUFormula hc.shift.isUFormula,
      foundationEnvFormula_or _ hb.isUFormula hc.isUFormula,simulOr,simulOr,
      ih _ (lt_or_left b c) n w v hb hw hv hws hvs hiw ((lt_or_left b c).le.trans hg),
      ih _ (lt_or_right b c) n w v hc hw hv hws hvs hiw ((lt_or_right b c).le.trans hg)]
  · rw [shift_all hb.isUFormula,
      foundationEnvFormula_all _ hb.shift.isUFormula,foundationEnvFormula_all _ hb.isUFormula,
      foundationEnvFormula_rename_final hb.shift hv
        (fun i hi => hvs i hi _ _ (foundationEnvTemp_mod _)),
      foundationEnvFormula_rename_final hb hw
        (fun i hi => hws i hi _ _ (foundationEnvTemp_mod _))]
    have hbn : foundationEnvBinder (Bootstrapping.shift ℒₒᵣ b) = foundationEnvBinder b := by
      simp [foundationEnvBinder,formulaComplexity_shift hb.isUFormula]
    rw [hbn,simulAll hy (foundationEnvBinder_mod b),simulAll hx (foundationEnvBinder_mod b)]
    rw [ih b (by simp) (n+1) _ _ hb
      (by simp [hw]) (by simp [hv]) (finalBoundEnv_cons hws) (finalBoundEnv_cons hvs)
      (hiw.push hx hy (foundationEnvBinder_mod b))
      ((show b < (^∀ b : V) by simp).le.trans hg)]
  · rw [shift_ex hb.isUFormula,
      foundationEnvFormula_ex _ hb.shift.isUFormula,foundationEnvFormula_ex _ hb.isUFormula,
      foundationEnvFormula_rename_final hb.shift hv
        (fun i hi => hvs i hi _ _ (foundationEnvTemp_mod _)),
      foundationEnvFormula_rename_final hb hw
        (fun i hi => hws i hi _ _ (foundationEnvTemp_mod _))]
    have hbn : foundationEnvBinder (Bootstrapping.shift ℒₒᵣ b) = foundationEnvBinder b := by
      simp [foundationEnvBinder,formulaComplexity_shift hb.isUFormula]
    rw [hbn,simulEx hy (foundationEnvBinder_mod b),simulEx hx (foundationEnvBinder_mod b)]
    rw [ih b (by simp) (n+1) _ _ hb
      (by simp [hw]) (by simp [hv]) (finalBoundEnv_cons hws) (finalBoundEnv_cons hvs)
      (hiw.push hx hy (foundationEnvBinder_mod b))
      ((show b < (^∃ b : V) by simp).le.trans hg)]

private theorem simulAct {xs ts y r f : V}
    (hx : OddKeys xs) (hy : y % 4 = 0) (hr : Code.ClosedTerm r)
    (ht : ClosedUpTo (len xs) ts) :
    Code.replace y r (simul xs ts f) = simul xs ts (Code.replace y r f) := by
  unfold simul
  have fresh : ∀ i < len xs, xs.[i] ≠ y := OddKeys.fresh hx hy
  have H : ∀ n : V, n ≤ len xs →
      Code.replace y r (simulUpTo n xs ts f) = simulUpTo n xs ts (Code.replace y r f) := by
    intro n
    induction n using paInd
    · arith_def
    case z => simp
    case step n ih =>
      intro hn
      have hn' : n < len xs := succ_le_iff_lt.mp hn
      rw [simulUpTo_succ,simulUpTo_succ,
        commute_formula (fresh n hn').symm (hr _ _) (ht n hn' _ _), ih hn'.le]
  exact H _ le_rfl

private theorem freeDecode {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) :
    foundationEnvFormula 0 (free ℒₒᵣ p) =
      foundationEnvFormula (Code.variableTerm 1 ∷ 0) (Bootstrapping.shift ℒₒᵣ p) := by
  unfold free
  have hterm : IsSemiterm ℒₒᵣ (0:V) (^& (0:V)) := by simp
  rw [foundationEnvFormula_sourceSubsts1 hp.shift hterm (by simp) (by intro i hi; simp at hi)]
  · simp
  · intro x r hx
    have hh : (1:V) ≠ x := by
      intro e; rw [← e] at hx; simp at hx
    simp [hh]

namespace OldKernel

set_option maxHeartbeats 2400000 in
/-- Eigenvariable opening for the old checker, with exact arithmetic
equality of the two closed bodies for each numeral instance. -/
theorem vectorRead_all {T : V → Prop} (cl : Clauses T)
    {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) (e : V) :
    VectorRead T (^∀ p) e ↔ ∀ a : V, VectorRead T (free ℒₒᵣ p) (a ∷ e) := by
  let g := (max (^∀ p : V) (free ℒₒᵣ p)+1)*4
  have bd (q : V) (h : q ≤ max (^∀ p : V) (free ℒₒᵣ p)) : (q+1)*4 ≤ g :=
    mul_le_mul_of_nonneg_right (add_le_add_right h 1) (zero_le _)
  have hg1 : ((^∀ p : V)+1)*4 ≤ g := bd _ (le_max_left _ _)
  have hg2 : (free ℒₒᵣ p+1)*4 ≤ g+1 := (bd _ (le_max_right _ _)).trans le_self_add
  have hpG : p ≤ g := ((show p < (^∀ p : V) by simp).le.trans
    (show (^∀ p : V) ≤ (^∀ p : V)+1 from le_self_add)).trans
      ((le_mul_of_one_le_right (zero_le _) (by simp)).trans hg1)
  have hall : IsFormula ℒₒᵣ (^∀ p : V) := by exact (IsSemiformula.all (L := ℒₒᵣ)).mpr (by simpa using hp)
  unfold VectorRead kernelDecoder Dx Dof
  simp only [legal_restr,true_and]
  rw [← vectorClose_eq hall.isUFormula hg1]
  simp_rw [← vectorClose_eq hp.free.isUFormula hg2]
  have hd : Code.Sent (simul (oddNames g) (numList (vectorValTable g e))
      (foundationEnvFormula 0 (^∀ p))) := by
    rw [vectorClose_eq hall.isUFormula hg1]
    exact sent_close (legal_restr _ _)
  simp only [foundationEnvFormula_all _ hp.isUFormula,
    simulAll (oddNames_keys _) (foundationEnvBinder_mod p)] at hd ⊢
  rw [cl.allQ _ _ hd]
  apply forall_congr'
  intro a
  have hts : ClosedUpTo (len (oddNames g)) (numList (vectorValTable g e)) := by
    intro j hj
    exact numList_closed (vectorValTable g e) j (by simpa only [oddNames_len,vectorValTable_len] using hj)
  rw [simulAct (oddNames_keys _) (foundationEnvBinder_mod p) (Code.num_closed a) hts,
    foundationEnvFormula_instance (w := (0:V)) (n := (0:V)) (by simpa using hp) (by simp) (Code.num_closed a)
      (by intro i hi; simp at hi) (by intro i hi; simp at hi),freeDecode hp]
  have hImages : ShiftImages g (oddNames g) (numList (vectorValTable g e))
      (oddNames (g+1)) (numList (vectorValTable (g+1) (a ∷ e))) := by
    intro i hi
    rw [oddSimul_hit (show i+1 < g+1 by simpa using hi),oddSimul_hit hi,nth_adjoin_succ]
  have h1 : ShiftBound (oddNames g) (numList (vectorValTable g e))
      (oddNames (g+1)) (numList (vectorValTable (g+1) (a ∷ e))) 1
      (Code.num a ∷ 0) (Code.variableTerm 1 ∷ 0) := by
    intro i hi
    rw [lt_one_iff_eq_zero.mp hi]
    simp only [nth_adjoin_zero]
    have hHit := oddSimul_hit (g := g+1) (e := a ∷ e) (i := 0) (by simp)
    simp only [zero_mul,zero_add,nth_adjoin_zero] at hHit
    rw [hHit]
    have hcl : simulTerm (oddNames g) (numList (vectorValTable g e)) (Code.num a) = Code.num a :=
      simulTerm_closed _ _ (Code.num_closed a) _
    rw [hcl]
  have hl : FinalBoundEnv 1 (Code.num a ∷ (0:V)) := by
    intro i hi x r _
    rw [lt_one_iff_eq_zero.mp hi,nth_adjoin_zero]
    exact Code.num_closed a x r
  have hr : FinalBoundEnv 1 (Code.variableTerm 1 ∷ (0:V)) := by
    intro i hi x r hmod
    rw [lt_one_iff_eq_zero.mp hi,nth_adjoin_zero]
    have hne : (1:V) ≠ x := by
      intro he; rw [← he] at hmod; simp at hmod
    simp [hne]
  rw [formulaShift_simul_bound _ _ _ _ _ (oddNames_keys _) (oddNames_keys _) hImages _
    1 _ _ hp (by simp) (by simp) hl hr h1 hpG]

end OldKernel

end PropSnd.Reflection
