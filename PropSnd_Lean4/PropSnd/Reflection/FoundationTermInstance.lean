import PropSnd.Reflection.FoundationNamedFormulaFresh
import PropSnd.Reflection.FoundationNamedFormulaSourceSubst

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1600000

theorem oddName_ne_mult4 {x : V} (hx : x % 4 = 0) (i : V) :
    x ≠ i*2+1 := by
  intro he
  have hzero : x % 2 = 0 := by
    have hr : (x / 4) * 4 = x := by
      simpa [hx,mul_comm] using (div_add_mod x 4)
    rw [←hr, show (4:V) = 2*2 by exact_mod_cast (by decide : (4:Nat) = 2*2), ←mul_assoc]
    simp
  rw [he, mod_mul_add_of_lt i 2 (by simp : (1:V) < 2)] at hzero
  exact (by simp : (1:V) ≠ 0) hzero

theorem evenName_ne_odd {x : V} (hx : x % 4 = 2) (i : V) :
    x ≠ i*2+1 := by
  intro he
  have hr : (x / 4) * 4 + 2 = x := by simpa [hx,mul_comm] using (div_add_mod x 4)
  have hzero : x % 2 = 0 := by
    rw [←hr, show (4:V) = 2*2 by exact_mod_cast (by decide : (4:Nat) = 2*2), ←mul_assoc]
    simp
  rw [he, mod_mul_add_of_lt i 2 (by simp : (1:V) < 2)] at hzero
  exact (by simp : (1:V) ≠ 0) hzero

/-- The arithmetic decoder has no binders outside residue zero; the order
guard uses zero, and logical binders use a positive multiple of four. -/
theorem foundationEnvFormula_nonzeroResidue_noBinder :
    ∀ p w x : V, IsUFormula ℒₒᵣ p → x % 4 ≠ 0 →
      NoBinder x (foundationEnvFormula w p) := by
  apply paStrong
  · arith_def
  intro p ih w x hp hx
  have hz : (0:V) ≠ x := fun he => hx (by simp [←he])
  rcases hp.case with
    (⟨k,R,a,hR,ha,rfl⟩ | ⟨k,R,a,hR,ha,rfl⟩ | rfl | rfl |
     ⟨b,c,hb,hc,rfl⟩ | ⟨b,c,hb,hc,rfl⟩ | ⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩)
  · rw [foundationEnvFormula_rel _ hR ha]
    by_cases h : R = 0 <;> simp [h,guardLess,Code.exQ,hz]
  · rw [foundationEnvFormula_nrel _ hR ha]
    by_cases h : R = 0 <;> simp [h,guardLess,Code.exQ,hz]
  · simp
  · simp
  · rw [foundationEnvFormula_and _ hb hc, noBinder_and]
    exact ⟨ih _ (by simp) w x hb hx, ih _ (by simp) w x hc hx⟩
  · rw [foundationEnvFormula_or _ hb hc, noBinder_or]
    exact ⟨ih _ (by simp) w x hb hx, ih _ (by simp) w x hc hx⟩
  · rw [foundationEnvFormula_all _ hb, noBinder_all]
    refine ⟨fun he => hx (he ▸ foundationEnvBinder_mod b), ?_⟩
    unfold foundationEnvRename
    rw [noBinder_replace]
    exact ih _ (by simp) _ x hb hx
  · rw [foundationEnvFormula_ex _ hb, noBinder_ex]
    refine ⟨fun he => hx (he ▸ foundationEnvBinder_mod b), ?_⟩
    unfold foundationEnvRename
    rw [noBinder_replace]
    exact ih _ (by simp) _ x hb hx

/-- A decoded term with no bound slots is stable against replacing any
zero- or two-residue variable name. -/
theorem foundationEnvTerm_even_fixed {t x : V} (ht : IsSemiterm ℒₒᵣ 0 t)
    (hx : x % 4 = 0 ∨ x % 4 = 2) (r : V) :
    Code.replaceTerm x r (foundationEnvTerm 0 t) = foundationEnvTerm 0 t :=
  (foundationEnvTerm_replace_of_entries ht
    (by intro i hi; simp at hi)
    (hx.elim oddName_ne_mult4 evenName_ne_odd)).symm

/-- Exact opening for a possibly non-closed term that is stable at every
temporary name, not just the closed numeral witnesses. -/
theorem foundationEnvFormula_instance_tempStable {p w n r : V}
    (hp : IsSemiformula ℒₒᵣ (n+1) p) (hw : len w = n)
    (hr : ∀ t : V, t % 4 = 2 → ∀ u, Code.replaceTerm t u r = r)
    (hfinal : ∀ i < n, Code.replaceTerm (foundationEnvBinder p) 0 w.[i] = w.[i])
    (htemp : ∀ i < n, Code.replaceTerm (foundationEnvTemp w) r w.[i] = w.[i]) :
    Code.replace (foundationEnvBinder p) r (foundationEnvRename w p
        (foundationEnvFormula (foundationEnvPush w) p)) =
      foundationEnvFormula (r ∷ w) p := by
  have hlt : formulaComplexity ℒₒᵣ p * 4 < foundationEnvBinder p := by
    unfold foundationEnvBinder
    rw [add_mul,one_mul]
    exact lt_add_of_pos_right _ (by simp)
  have hbMod := foundationEnvBinder_mod p
  have htempNe : foundationEnvTemp w ≠ foundationEnvBinder p := by
    intro he
    have hm := foundationEnvTemp_mod w
    rw [he,hbMod] at hm
    exact (by simp : (0:V) ≠ 2) hm
  have hentries : ∀ i < n+1, Code.replaceTerm (foundationEnvBinder p) 0
      (foundationEnvPush w).[i] = (foundationEnvPush w).[i] := by
    intro i hi
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · simp [foundationEnvPush,htempNe]
    · simp only [foundationEnvPush, nth_adjoin_succ]
      exact hfinal j (by simpa using hi)
  unfold foundationEnvRename
  rw [freshRename_cancel _
    (foundationEnvFormula_noBinder p (n+1) (foundationEnvPush w) _ hp hlt)
    (foundationEnvFormula_fresh p (n+1) (foundationEnvPush w) _ hp hlt hbMod
      (oddName_ne_mult4 hbMod) hentries)]
  exact (foundationEnvFormula_push_replace_tempStable hp hw hr htemp).symm

end PropSnd.Reflection
