import PropSnd.Reflection.FoundationFormulaFreeOdd
import PropSnd.Reflection.FoundationNamedFormulaSourceSubst

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert
open scoped LO.FirstOrder.Arithmetic
open Code
set_option maxHeartbeats 1800000
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem term_fixed_nonfree :
    ∀ t n w x : V, IsSemiterm ℒₒᵣ n t →
    (∀ i < n, Code.replaceTerm x 0 w.[i] = w.[i]) →
    termShift ℒₒᵣ t = t → Code.replaceTerm x 0 (foundationEnvTerm w t) = foundationEnvTerm w t := by
  apply paStrong
  · arith_def
  intro t ih n w x ht hW hs
  rcases (IsSemiterm.case_iff (L := ℒₒᵣ)).mp ht with
    ⟨i,hi,rfl⟩ | ⟨i,rfl⟩ | ⟨k,f,v,hf,hv,rfl⟩
  · simpa using hW i hi
  · rw [termShift_fvar (L := ℒₒᵣ), qqFvar_inj] at hs
    exact (by simp : i+1 ≠ i) hs |>.elim
  · rw [termShift_func hf hv.isUTerm, qqFunc_inj] at hs
    have he (i : V) (hi : i < k) : termShift ℒₒᵣ v.[i] = v.[i] :=
      (nth_termShiftVec hv.isUTerm hi).symm.trans (congrArg (fun v => nth v i) hs.2.2)
    have hd (i : V) (hi : i < k) :
        Code.replaceTerm x 0 (foundationEnvTerm w v.[i]) = foundationEnvTerm w v.[i] :=
      ih _ (nth_lt_qqFunc_of_lt (k := k) (f := f) (hv.lh ▸ hi)) n w x (hv.nth hi) hW (he i hi)
    rw [foundationEnvTerm_arity hf hv.isUTerm]
    by_cases hk : k = 0
    · have htwo : Code.ClosedTerm (2 : V) := by
        intro y r
        simpa [Code.succ] using Code.sub_succ y r (0:V)
      by_cases h : f = 0
      · simp [hk,h]
      · simp only [hk,h,if_pos,if_false]
        exact htwo _ _
    · have hsize : k = 2 := by
        rcases LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isFunc_iff_LOR.mp hf with h | h | h | h
        · exact (hk h.1).elim
        · exact (hk h.1).elim
        · exact h.1
        · exact h.1
      have h0 : (0 : V) < k := by simp [hsize]
      have h1 : (1 : V) < k := by simp [hsize]
      by_cases hf' : f = 0 <;>
        simp [hk,hf',Code.sub_add,Code.sub_mul, hd 0 h0,hd 1 h1]

private theorem even_ne_odd {x i : V} (h : x % 2 = 0) : x ≠ i*2+1 := by
  intro he
  have hm := congrArg (fun y : V => y % 2) he
  simp [h, mod_mul_add] at hm

private theorem even_of_mod4 {x : V} {j : ℕ} (h : x % 4 = j) (hj : j = 0 ∨ j = 2) :
    x % 2 = 0 := by
  have hD : (2 : V) ∣ 4 := ⟨2, by exact_mod_cast (by decide : (4:ℕ) = 2*2)⟩
  have hr : (2 : V) ∣ x % 4 := by rw [h]; rcases hj with rfl | rfl <;> simp
  obtain ⟨a,ha⟩ := dvd_mul_of_dvd_left hD (x/4)
  obtain ⟨b,hb⟩ := hr
  exact mod_eq_zero_iff_dvd.mpr ⟨a+b, by rw [← div_add_mod x 4,ha,hb,mul_add]⟩

private theorem binder_ne_odd (p i : V) : foundationEnvBinder p ≠ i*2+1 := by
  apply even_ne_odd
  exact even_of_mod4 (by simpa using foundationEnvBinder_mod p) (Or.inl rfl)

private theorem temp_ne_odd (w i : V) : foundationEnvTemp w ≠ i*2+1 := by
  apply even_ne_odd
  exact even_of_mod4 (by simpa using foundationEnvTemp_mod w) (Or.inr rfl)

open private finalBoundEnv_cons from PropSnd.Reflection.FoundationNamedFormulaSourceSubst

/-- Source formulas fixed by the free-variable shift have no native odd
occurrence. The sole potential odd occurrences must originate in the supplied
bound entries; the assumption below excludes the chosen name there. -/
theorem foundationEnvFormula_shiftFixed_noOdd :
    ∀ p n w i : V, IsSemiformula ℒₒᵣ n p → Bootstrapping.shift ℒₒᵣ p = p →
      len w = n → FinalBoundEnv n w →
      (∀ j < n, Code.replaceTerm (i*2+1) 0 w.[j] = w.[j]) →
      Code.replace (i*2+1) 0 (foundationEnvFormula w p) = foundationEnvFormula w p := by
  apply paStrong
  · unfold FinalBoundEnv
    arith_def
  intro p ih n w i hp hs hl hw hW
  rcases (IsSemiformula.case_iff (L := ℒₒᵣ)).mp hp with
    (⟨k,R,a,hR,ha,rfl⟩ | ⟨k,R,a,hR,ha,rfl⟩ | rfl | rfl |
     ⟨p,q,hb,hq,rfl⟩ | ⟨p,q,hb,hq,rfl⟩ | ⟨p,hb,rfl⟩ | ⟨p,hb,rfl⟩)
  · rw [shift_rel hR ha.isUTerm, qqRel_inj] at hs
    have h := hs.2.2
    have hsize : k = 2 := (LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isRel_iff_LOR.mp hR).elim And.left And.left
    have he (j : V) (hj : j < k) : termShift ℒₒᵣ a.[j] = a.[j] :=
      (nth_termShiftVec ha.isUTerm hj).symm.trans (congrArg (fun a => nth a j) h)
    have h0 : (0:V) < k := by simp [hsize]
    have h1 : (1:V) < k := by simp [hsize]
    have hh := term_fixed_nonfree _ _ _ _ (ha.nth h0) hW (he 0 h0)
    have hh' := term_fixed_nonfree _ _ _ _ (ha.nth h1) hW (he 1 h1)
    rw [foundationEnvFormula_rel _ hR ha.isUTerm]
    by_cases heR : R = 0
    · simp [heR,hh,hh']
    · simp [heR,guardLess_subst (even_ne_odd (by simp : (0:V)%2=0)),hh,hh']
  · rw [shift_nrel hR ha.isUTerm, qqNRel_inj] at hs
    have h := hs.2.2
    have hsize : k = 2 := (LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isRel_iff_LOR.mp hR).elim And.left And.left
    have he (j : V) (hj : j < k) : termShift ℒₒᵣ a.[j] = a.[j] :=
      (nth_termShiftVec ha.isUTerm hj).symm.trans (congrArg (fun a => nth a j) h)
    have h0 : (0:V) < k := by simp [hsize]
    have h1 : (1:V) < k := by simp [hsize]
    have hh := term_fixed_nonfree _ _ _ _ (ha.nth h0) hW (he 0 h0)
    have hh' := term_fixed_nonfree _ _ _ _ (ha.nth h1) hW (he 1 h1)
    rw [foundationEnvFormula_nrel _ hR ha.isUTerm, Code.sub_neg]
    by_cases heR : R = 0
    · simp [heR,hh,hh']
    · simp [heR,guardLess_subst (even_ne_odd (by simp : (0:V)%2=0)),hh,hh']
  · simp
  · simp
  · rw [shift_and hb.isUFormula hq.isUFormula, qqAnd_inj] at hs
    rw [foundationEnvFormula_and w hb.isUFormula hq.isUFormula, Code.sub_and,
      ih p (lt_K!_left p q) n w i hb hs.1 hl hw hW, ih q (lt_K!_right p q) n w i hq hs.2 hl hw hW]
  · rw [shift_or hb.isUFormula hq.isUFormula, qqOr_inj] at hs
    rw [foundationEnvFormula_or w hb.isUFormula hq.isUFormula, Code.sub_or,
      ih p (lt_or_left p q) n w i hb hs.1 hl hw hW, ih q (lt_or_right p q) n w i hq hs.2 hl hw hW]
  · rw [shift_all hb.isUFormula, qqAll_inj] at hs
    rw [foundationEnvFormula_all w hb.isUFormula,
      foundationEnvFormula_rename_final hb hl (fun j hj => hw j hj _ _ (foundationEnvTemp_mod w)),
      Code.sub_allQ, if_neg (binder_ne_odd p i)]
    congr 1
    apply ih p (by simp) (n+1) _ i hb hs (by simp [hl]) (finalBoundEnv_cons hw)
    intro j hj
    rcases zero_or_succ j with rfl | ⟨j,rfl⟩
    · simp [binder_ne_odd p i]
    · simpa using hW j (by simpa using hj)
  · rw [shift_ex hb.isUFormula, qqEx_inj] at hs
    rw [foundationEnvFormula_ex w hb.isUFormula,
      foundationEnvFormula_rename_final hb hl (fun j hj => hw j hj _ _ (foundationEnvTemp_mod w)),
      sub_ex, if_neg (binder_ne_odd p i)]
    congr 1
    apply ih p (by simp) (n+1) _ i hb hs (by simp [hl]) (finalBoundEnv_cons hw)
    intro j hj
    rcases zero_or_succ j with rfl | ⟨j,rfl⟩
    · simp [binder_ne_odd p i]
    · simpa using hW j (by simpa using hj)

end PropSnd.Reflection
