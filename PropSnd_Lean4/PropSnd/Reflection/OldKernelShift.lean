import PropSnd.Reflection.OldKernelBoolean
import PropSnd.Reflection.FoundationQuantDualStep
import PropSnd.Reflection.FoundationNamedFormulaSourceSubst

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Hilbert.Simul PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private instance simTerm_def :
    Language.DefinableFunction₃ ℒₒᵣ (simulTerm (V := V)) := by
  unfold simulTerm
  arith_def

private instance simFormula_def :
    Language.DefinableFunction₃ ℒₒᵣ (simul (V := V)) := by
  unfold simul
  arith_def

private def OddKeys (xs : V) : Prop :=
  ∀ i < len xs, ∃ j, xs.[i] = j*2+1

private theorem OddKeys.fresh {xs x : V} (h : OddKeys xs) (hx : x % 4 = 0) :
    ∀ i < len xs, xs.[i] ≠ x := by
  intro i hi he
  obtain ⟨j,hj⟩ := h i hi
  have even : x % 2 = 0 := by
    rw [← div_add_mod x 4, hx, add_zero]
    have hn : (4 : V) = 2*2 := by exact_mod_cast (by decide : (4:Nat) = 2*2)
    simp only [hn]
    rw [mul_comm (2*2) (x/ (2*2)), ← mul_assoc, mod_mul_self_left]
  rw [← he,hj,mod_mul_add_of_lt j 2 (by simp : (1:V)<2)] at even
  exact (by simp : (1 : V) ≠ 0) even

private def ShiftImages (g xs ts ys ss : V) : Prop :=
  ∀ i < g, simulTerm ys ss (Code.variableTerm ((i+1)*2+1)) =
    simulTerm xs ts (Code.variableTerm (i*2+1))

set_option maxHeartbeats 2000000 in
private theorem termShift_simul (xs ts ys ss w g : V)
    (hx : OddKeys xs) (hy : OddKeys ys) (hw : FinalNamedSlots w)
    (him : ShiftImages g xs ts ys ss) :
    ∀ t : V, IsSemiterm ℒₒᵣ (len w) t → t ≤ g →
      simulTerm ys ss (foundationEnvTerm w (termShift ℒₒᵣ t)) =
        simulTerm xs ts (foundationEnvTerm w t) := by
  apply paStrong
  · haveI : 𝚺₁-Function₂ (foundationEnvTerm : V → V → V) := foundationEnvTerm_definable
    haveI : 𝚺₁-Function₁ (termShift (V := V) ℒₒᵣ) := termShift.definable
    arith_def
  intro t ih ht hg
  rcases (IsSemiterm.case_iff (L := ℒₒᵣ)).mp ht with
    ⟨i,hi,rfl⟩ | ⟨i,rfl⟩ | ⟨k,f,v,hf,hv,rfl⟩
  · obtain ⟨x,hmod,he⟩ := hw i hi
    simp only [termShift_bvar,foundationEnvTerm_bvar,he,simulTerm]
    rw [simulTerm_var_fresh _ _ _ _ (hy.fresh hmod),simulTerm_var_fresh _ _ _ _ (hx.fresh hmod)]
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

open private finalNamedSlots_tempFixed from PropSnd.Reflection.FoundationQuantDualStep

private theorem simulNot (xs ts p : V) :
    simul xs ts (Code.neg p) = Code.neg (simul xs ts p) :=
  PropSnd.Hilbert.Simul.simul_neg _ _ _ _

private theorem simulAnd (xs ts p q : V) :
    simul xs ts (Code.and p q) = Code.and (simul xs ts p) (simul xs ts q) :=
  PropSnd.Hilbert.Simul.simul_and _ _ _ _ _

private theorem simulOr (xs ts p q : V) :
    simul xs ts (Code.or p q) = Code.or (simul xs ts p) (simul xs ts q) := by
  change simul xs ts (Code.neg (Code.and (Code.neg p) (Code.neg q))) = _
  rw [simulNot,simulAnd,simulNot,simulNot]
  rfl

private theorem simulAll {xs ts y q : V} (hx : OddKeys xs) (hy : y % 4 = 0) :
    simul xs ts (Code.allQ y q) = Code.allQ y (simul xs ts q) :=
  PropSnd.Hilbert.Simul.simul_allQ_fresh _ _ _ _ _ (hx.fresh hy)

private theorem simulEx {xs ts y q : V} (hx : OddKeys xs) (hy : y % 4 = 0) :
    simul xs ts (Code.exQ y q) = Code.exQ y (simul xs ts q) := by
  unfold Code.exQ
  rw [simulNot,simulAll hx hy,simulNot]

private theorem simulEqn (xs ts t u : V) :
    simul xs ts (Code.eqn t u) = Code.eqn (simulTerm xs ts t) (simulTerm xs ts u) :=
  PropSnd.Hilbert.Simul.simul_eqn _ _ _ _ _

private theorem simulGuard {xs ts t u : V} (hx : OddKeys xs) :
    simul xs ts (guardLess 0 t u) = guardLess 0 (simulTerm xs ts t) (simulTerm xs ts u) := by
  unfold guardLess
  rw [simulEx hx (by simp),simulEqn]
  unfold simulTerm
  rw [simulTerm_add,simulTerm_succ,simulTerm_var_fresh _ _ _ _ (hx.fresh (by simp))]

set_option maxHeartbeats 2600000 in
private theorem formulaShift_simul (xs ts ys ss g : V)
    (hx : OddKeys xs) (hy : OddKeys ys) (him : ShiftImages g xs ts ys ss) :
    ∀ p w : V, IsSemiformula ℒₒᵣ (len w) p → FinalNamedSlots w → p ≤ g →
      simul ys ss (foundationEnvFormula w (Bootstrapping.shift ℒₒᵣ p)) =
        simul xs ts (foundationEnvFormula w p) := by
  apply paStrong
  · haveI : 𝚺₁-Function₂ (foundationEnvFormula : V → V → V) := foundationEnvFormula_definable
    haveI : 𝚺₁-Function₁ (Bootstrapping.shift (V := V) ℒₒᵣ) := shift.definable
    arith_def
  intro p ih w hp hw hg
  rcases (IsSemiformula.case_iff (L := ℒₒᵣ)).mp hp with
    (⟨k,R,a,hR,ha,rfl⟩ | ⟨k,R,a,hR,ha,rfl⟩ | rfl | rfl |
     ⟨b,c,hb,hc,rfl⟩ | ⟨b,c,hb,hc,rfl⟩ | ⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩)
  · rw [shift_rel hR ha.isUTerm,foundationEnvFormula_rel _ hR ha.termShiftVec.isUTerm,
        foundationEnvFormula_rel _ hR ha.isUTerm]
    have hs : k = 2 := (LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isRel_iff_LOR.mp hR).elim And.left And.left
    have h0 : (0:V) < k := by simp [hs]
    have h1 : (1:V) < k := by simp [hs]
    rw [nth_termShiftVec ha.isUTerm h0,nth_termShiftVec ha.isUTerm h1]
    have e0 := termShift_simul xs ts ys ss w g hx hy hw him _ (ha.nth h0)
      ((nth_lt_qqRel_of_lt (k := k) (r := R) (ha.lh ▸ h0)).le.trans hg)
    have e1 := termShift_simul xs ts ys ss w g hx hy hw him _ (ha.nth h1)
      ((nth_lt_qqRel_of_lt (k := k) (r := R) (ha.lh ▸ h1)).le.trans hg)
    by_cases h : R = 0 <;> simp [h,simulEqn,simulGuard hx,simulGuard hy,e0,e1]
  · rw [shift_nrel hR ha.isUTerm,foundationEnvFormula_nrel _ hR ha.termShiftVec.isUTerm,
        foundationEnvFormula_nrel _ hR ha.isUTerm,simulNot,simulNot]
    have hs : k = 2 := (LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isRel_iff_LOR.mp hR).elim And.left And.left
    have h0 : (0:V) < k := by simp [hs]
    have h1 : (1:V) < k := by simp [hs]
    rw [nth_termShiftVec ha.isUTerm h0,nth_termShiftVec ha.isUTerm h1]
    have e0 := termShift_simul xs ts ys ss w g hx hy hw him _ (ha.nth h0)
      ((nth_lt_qqNRel_of_lt (k := k) (r := R) (ha.lh ▸ h0)).le.trans hg)
    have e1 := termShift_simul xs ts ys ss w g hx hy hw him _ (ha.nth h1)
      ((nth_lt_qqNRel_of_lt (k := k) (r := R) (ha.lh ▸ h1)).le.trans hg)
    by_cases h : R = 0 <;> simp [h,simulEqn,simulGuard hx,simulGuard hy,e0,e1]
  · simp [simulEqn,simulTerm,simulTerm_closed,closed_zero']
  · simp [simulNot,simulEqn,simulTerm,simulTerm_closed,closed_zero']
  · rw [shift_and hb.isUFormula hc.isUFormula,
      foundationEnvFormula_and _ hb.shift.isUFormula hc.shift.isUFormula,
      foundationEnvFormula_and _ hb.isUFormula hc.isUFormula,simulAnd,simulAnd,
      ih _ (lt_K!_left b c) w hb hw ((lt_K!_left b c).le.trans hg),
      ih _ (lt_K!_right b c) w hc hw ((lt_K!_right b c).le.trans hg)]
  · rw [shift_or hb.isUFormula hc.isUFormula,
      foundationEnvFormula_or _ hb.shift.isUFormula hc.shift.isUFormula,
      foundationEnvFormula_or _ hb.isUFormula hc.isUFormula,simulOr,simulOr,
      ih _ (lt_or_left b c) w hb hw ((lt_or_left b c).le.trans hg),
      ih _ (lt_or_right b c) w hc hw ((lt_or_right b c).le.trans hg)]
  · rw [shift_all hb.isUFormula,
      foundationEnvFormula_all _ hb.shift.isUFormula,foundationEnvFormula_all _ hb.isUFormula,
      foundationEnvFormula_rename_final hb.shift rfl (finalNamedSlots_tempFixed hw _),
      foundationEnvFormula_rename_final hb rfl (finalNamedSlots_tempFixed hw _)]
    have hbn : foundationEnvBinder (Bootstrapping.shift ℒₒᵣ b) = foundationEnvBinder b := by
      simp [foundationEnvBinder,formulaComplexity_shift hb.isUFormula]
    rw [hbn,simulAll hy (foundationEnvBinder_mod b),simulAll hx (foundationEnvBinder_mod b)]
    rw [ih b (by simp) _ (by simpa using hb) (finalNamedSlots_push hw (foundationEnvBinder_mod b))
      ((show b < (^∀ b : V) by simp).le.trans hg)]
  · rw [shift_ex hb.isUFormula,
      foundationEnvFormula_ex _ hb.shift.isUFormula,foundationEnvFormula_ex _ hb.isUFormula,
      foundationEnvFormula_rename_final hb.shift rfl (finalNamedSlots_tempFixed hw _),
      foundationEnvFormula_rename_final hb rfl (finalNamedSlots_tempFixed hw _)]
    have hbn : foundationEnvBinder (Bootstrapping.shift ℒₒᵣ b) = foundationEnvBinder b := by
      simp [foundationEnvBinder,formulaComplexity_shift hb.isUFormula]
    rw [hbn,simulEx hy (foundationEnvBinder_mod b),simulEx hx (foundationEnvBinder_mod b)]
    rw [ih b (by simp) _ (by simpa using hb) (finalNamedSlots_push hw (foundationEnvBinder_mod b))
      ((show b < (^∃ b : V) by simp).le.trans hg)]

open private oddNames oddNames_len oddNames_nth odd_distinct
  from PropSnd.Reflection.FoundationOddEnvironment

private theorem oddNames_keys (g : V) : OddKeys (oddNames g) := by
  intro i hi
  exact ⟨i,oddNames_nth (by simpa using hi)⟩

private noncomputable def vectorValTable (g e : V) : V :=
  foundationOddProject g (foundationOddEnv e)

@[simp] private theorem vectorValTable_len (g e : V) : len (vectorValTable g e) = g := by
  simp [vectorValTable,foundationOddProject]

private theorem vectorValTable_nth {g e i : V} (hi : i < g) :
    (vectorValTable g e).[i] = e.[i] := by
  rw [vectorValTable,foundationOddProject_nth hi,foundationOddEnv_lookup]

set_option maxHeartbeats 1000000 in
private theorem oddSimul_hit {g e i : V} (hi : i < g) :
    simulTerm (oddNames g) (numList (vectorValTable g e)) (Code.variableTerm (i*2+1)) =
      Code.num e.[i] := by
  unfold simulTerm
  have h1 : i < len (oddNames g) := by simpa
  have h2 : i < len (vectorValTable g e) := by simpa
  have hcl : ClosedUpTo (len (oddNames g)) (numList (vectorValTable g e)) := by
    intro j hj
    have hj' : j < len (vectorValTable g e) := by simpa only [vectorValTable_len,oddNames_len] using hj
    exact numList_closed (vectorValTable g e) j hj'
  rw [← oddNames_nth hi,simulTerm_var_hit _ _ _ (odd_distinct g) hcl i h1,
    nth_numList h2,vectorValTable_nth hi]

set_option maxHeartbeats 1000000 in
private theorem vectorClose_eq {g e p : V} (hp : IsUFormula ℒₒᵣ p) (hg : (p+1)*4 ≤ g) :
    simul (oddNames g) (numList (vectorValTable g e)) (foundationEnvFormula 0 p) =
      close (foundationEnvFormula 0 p) (PropSnd.Witness.restr (foundationOddEnv e) (fvl (foundationEnvFormula 0 p))) := by
  have hc : ∀ x, FreeIn x (foundationEnvFormula 0 p) → ∃ i < len (oddNames g), (oddNames g).[i] = x := by
    intro x hx
    have hxg : x < g := by
      by_contra hn
      exact ((PropSnd.Witness.freeIn_iff_zero _ _).mp hx)
        (foundationEnvFormula_scope hp hg x 0 (le_of_not_gt hn))
    obtain ⟨i,rfl⟩ := foundationEnvFormula_nil_free_odd hp hx
    have hi : i < g :=
      (lt_of_le_of_lt (le_add_right (le_mul_of_one_le_right (zero_le _) (by simp))) hxg)
    exact ⟨i,by simpa,oddNames_nth hi⟩
  rw [simul_restr (odd_distinct g) (by simp) hc]
  congr 1
  apply nth_ext (by simp)
  intro i hi
  have hI : i < len (fvl (foundationEnvFormula 0 p)) := by simpa using hi
  rw [nth_restr hI,nth_restr hI]
  obtain ⟨j,hj,he⟩ := hc _ (fvl_free hI)
  rw [← he,lookup_zip (odd_distinct g) hj]
  have hj' : j < g := by simpa using hj
  rw [oddNames_nth hj',foundationOddEnv_lookup,vectorValTable_nth hj']

private theorem closeShift_eq {p e : V} (hp : IsFormula ℒₒᵣ p) :
    close (foundationEnvFormula 0 (Bootstrapping.shift ℒₒᵣ p))
      (PropSnd.Witness.restr (foundationOddEnv e) (fvl (foundationEnvFormula 0 (Bootstrapping.shift ℒₒᵣ p)))) =
    close (foundationEnvFormula 0 p)
      (PropSnd.Witness.restr (foundationOddEnv (sndIdx e)) (fvl (foundationEnvFormula 0 p))) := by
  let g := (max p (Bootstrapping.shift ℒₒᵣ p)+1)*4
  have bound (s : V) (h : s ≤ max p (Bootstrapping.shift ℒₒᵣ p)) : (s+1)*4 ≤ g :=
    mul_le_mul_of_nonneg_right (add_le_add_right h 1) (zero_le _)
  have hs : ((Bootstrapping.shift ℒₒᵣ p)+1)*4 ≤ g := bound _ (le_max_right _ _)
  have ht : (p+1)*4 ≤ g := bound _ (le_max_left _ _)
  rw [← vectorClose_eq hp.shift.isUFormula (hs.trans le_self_add),
    ← vectorClose_eq hp.isUFormula ht]
  have him : ShiftImages g (oddNames g) (numList (vectorValTable g (sndIdx e)))
      (oddNames (g+1)) (numList (vectorValTable (g+1) e)) := by
    intro i hi
    rw [oddSimul_hit (show i+1 < g+1 by simpa using hi),oddSimul_hit hi,nth_succ]
  exact formulaShift_simul _ _ _ _ _ (oddNames_keys _) (oddNames_keys _) him _
    0 (by simpa using hp) (by intro i hi; simp at hi)
    (le_trans (show p ≤ p+1 from le_self_add)
      ((le_mul_of_one_le_right (zero_le _) (by simp)).trans ht))

namespace OldKernel

theorem vectorRead_shiftTail {T : V → Prop} {p : V} (hp : IsFormula ℒₒᵣ p) (e : V) :
    VectorRead T (Bootstrapping.shift ℒₒᵣ p) e ↔ VectorRead T p (sndIdx e) := by
  unfold VectorRead kernelDecoder Dx Dof
  rw [closeShift_eq hp]
  simp only [legal_restr,true_and]

theorem vectorRead_shift {T : V → Prop} {p : V} (hp : IsFormula ℒₒᵣ p) (a e : V) :
    VectorRead T (Bootstrapping.shift ℒₒᵣ p) (a ∷ e) ↔ VectorRead T p e := by
  simpa only [sndIdx_adjoin] using (vectorRead_shiftTail (T := T) hp (a ∷ e))

end OldKernel

end PropSnd.Reflection
