import PropSnd.Reflection.FoundationNamedFormulaEnv
import PropSnd.Reflection.FoundationNamedTermSubst
import PropSnd.Arithmetic.Truth
import PropSnd.Reflection.InductionAxiom

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem foundationEnvTemp_push (w : V) :
    foundationEnvTemp w < foundationEnvTemp (foundationEnvPush w) := by
  unfold foundationEnvTemp foundationEnvPush
  simp only [len_adjoin]
  rw [mul_add, mul_one, add_assoc]
  exact add_lt_add_left (by simp) _

theorem foundationEnvBinder_mod (p : V) : foundationEnvBinder p % 4 = 0 := by
  simp [foundationEnvBinder]

theorem foundationEnvTemp_mod (w : V) : foundationEnvTemp w % 4 = 2 := by
  simpa [foundationEnvTemp, mul_comm] using Code.tag_mod (len w) 2 (by decide)

private theorem atomTerm (hTerm : ∀ {n t w w' x r : V},
    IsSemiterm ℒₒᵣ n t →
    (∀ i < n, w'.[i] = Code.replaceTerm x r w.[i]) →
    (∀ i, x ≠ i*2+1) →
    foundationEnvTerm w' t = Code.replaceTerm x r (foundationEnvTerm w t))
    {n k R a w w' x r : V} (hR : (ℒₒᵣ).IsRel k R) (ha : IsSemitermVec ℒₒᵣ k n a)
    (he : ∀ i < n, w'.[i] = Code.replaceTerm x r w.[i]) (hOdd : ∀ i, x ≠ i*2+1) :
    ∀ i < 2, foundationEnvTerm w' a.[i] = Code.replaceTerm x r (foundationEnvTerm w a.[i]) := by
  have hk : k = 2 := by
    rcases LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isRel_iff_LOR.mp hR with h | h <;> exact h.1
  intro i hi
  exact hTerm (ha.nth (hk ▸ hi)) he hOdd

set_option maxHeartbeats 2000000 in
/-- Literal substitution at a previous temporary variable commutes with decoding.
This does not by itself assert substitution in Foundation's input language. -/
theorem foundationEnvFormula_replace_of_entries :
    ∀ p n w w' x r : V,
      IsSemiformula ℒₒᵣ n p → len w = n → len w' = n →
      x % 4 = 2 → x < foundationEnvTemp w → (∀ i, x ≠ i*2+1) → Code.ClosedTerm r →
      (∀ i < n, w'.[i] = Code.replaceTerm x r w.[i]) →
      foundationEnvFormula w' p = Code.replace x r (foundationEnvFormula w p) := by
  apply paStrong
  · unfold foundationEnvTemp Code.ClosedTerm
    arith_def
  intro p ih n w w' x r hP hL hL' hmod hlt hOdd hClosed hEntries
  have hx0 : (0:V) ≠ x := by
    rintro rfl
    simp at hmod
  have htEq : foundationEnvTemp w' = foundationEnvTemp w := by
    simp [foundationEnvTemp, hL, hL']
  have htNe : foundationEnvTemp w ≠ x := (ne_of_lt hlt).symm
  have hInner (c : V) : foundationEnvBinder c ≠ x := by
    intro hh
    rw [← hh, foundationEnvBinder_mod] at hmod
    exact (by simp : (0:V) ≠ 2) hmod
  have pushLength (u : V) : len (foundationEnvPush u) = len u+1 := by
    simp [foundationEnvPush]
  have pushEntries : ∀ i < n+1, (foundationEnvPush w').[i] =
      Code.replaceTerm x r (foundationEnvPush w).[i] := by
    intro i hi
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · simp [foundationEnvPush, htEq, htNe]
    · simp only [foundationEnvPush, nth_adjoin_succ]
      exact hEntries j (by simpa using hi)
  have comm (c a : V) :
      Code.replace x r (foundationEnvRename w c a) =
        foundationEnvRename w c (Code.replace x r a) := by
    unfold foundationEnvRename
    exact commute_formula htNe.symm (hClosed _ _) (by simp [hInner c]) a
  rcases (IsSemiformula.case_iff (L := ℒₒᵣ)).mp hP with
    (⟨k,R,a,hR,ha,rfl⟩ | ⟨k,R,a,hR,ha,rfl⟩ | rfl | rfl |
     ⟨b,c,hb,hc,rfl⟩ | ⟨b,c,hb,hc,rfl⟩ | ⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩)
  · have hO := atomTerm (fun ht hE hO => foundationEnvTerm_replace_of_entries ht hE hO) hR ha hEntries hOdd
    rw [foundationEnvFormula_rel _ hR ha.isUTerm, foundationEnvFormula_rel _ hR ha.isUTerm,
      hO 0 (by simp), hO 1 (by simp)]
    by_cases h : R = 0 <;> simp [h, guardLess_subst hx0]
  · have hO := atomTerm (fun ht hE hO => foundationEnvTerm_replace_of_entries ht hE hO) hR ha hEntries hOdd
    rw [foundationEnvFormula_nrel _ hR ha.isUTerm, foundationEnvFormula_nrel _ hR ha.isUTerm,
      hO 0 (by simp), hO 1 (by simp)]
    by_cases h : R = 0 <;> simp [h, guardLess_subst hx0]
  · simp
  · simp
  · rw [foundationEnvFormula_and _ hb.isUFormula hc.isUFormula,
      foundationEnvFormula_and _ hb.isUFormula hc.isUFormula, Code.sub_and,
      ih _ (by simp) _ w w' x r hb hL hL' hmod hlt hOdd hClosed hEntries,
      ih _ (by simp) _ w w' x r hc hL hL' hmod hlt hOdd hClosed hEntries]
  · rw [foundationEnvFormula_or _ hb.isUFormula hc.isUFormula,
      foundationEnvFormula_or _ hb.isUFormula hc.isUFormula, Code.sub_or,
      ih _ (by simp) _ w w' x r hb hL hL' hmod hlt hOdd hClosed hEntries,
      ih _ (by simp) _ w w' x r hc hL hL' hmod hlt hOdd hClosed hEntries]
  · rw [foundationEnvFormula_all _ hb.isUFormula, foundationEnvFormula_all _ hb.isUFormula,
      Code.sub_allQ, if_neg (hInner b), comm,
      ← ih _ (by simp) _ (foundationEnvPush w) (foundationEnvPush w') x r hb
        (by rw [pushLength,hL]) (by rw [pushLength,hL']) hmod
        (lt_trans hlt (foundationEnvTemp_push w)) hOdd hClosed pushEntries]
    unfold foundationEnvRename
    rw [htEq]
  · rw [foundationEnvFormula_ex _ hb.isUFormula, foundationEnvFormula_ex _ hb.isUFormula,
      sub_ex, if_neg (hInner b), comm,
      ← ih _ (by simp) _ (foundationEnvPush w) (foundationEnvPush w') x r hb
        (by rw [pushLength,hL]) (by rw [pushLength,hL']) hmod
        (lt_trans hlt (foundationEnvTemp_push w)) hOdd hClosed pushEntries]
    unfold foundationEnvRename
    rw [htEq]

/-- Change the top placeholder into an actual closed term. The tail must
not mention that placeholder. This does not require coding any choices. -/
theorem foundationEnvFormula_push_replace {p w n r : V}
    (hp : IsSemiformula ℒₒᵣ (n+1) p) (hw : len w = n)
    (hr : Code.ClosedTerm r)
    (hfree : ∀ i < n, Code.replaceTerm (foundationEnvTemp w) r w.[i] = w.[i]) :
    foundationEnvFormula (r ∷ w) p =
      Code.replace (foundationEnvTemp w) r (foundationEnvFormula (foundationEnvPush w) p) := by
  have hOdd : ∀ i : V, foundationEnvTemp w ≠ i*2+1 := by
    intro i he
    have hh : foundationEnvTemp w % 2 = 0 := by
      rw [show foundationEnvTemp w = (2 * len w + 1) * 2 by
        unfold foundationEnvTemp
        rw [add_mul, one_mul, mul_comm 2 (len w), mul_assoc]
        rw [show (2:V)*2 = 4 by exact_mod_cast (by decide : (2:Nat)*2 = 4), mul_comm (len w) 4]]
      simp
    rw [he] at hh
    have hi : (i*2+1) % 2 = 1 := mod_mul_add_of_lt i 2 (by simp)
    rw [hi] at hh
    exact (by simp : (1 : V) ≠ 0) hh
  refine foundationEnvFormula_replace_of_entries p (n+1) (foundationEnvPush w) (r ∷ w)
    (foundationEnvTemp w) r hp
    (by simp [foundationEnvPush,hw]) (by simp [hw])
    (foundationEnvTemp_mod w) (foundationEnvTemp_push w) hOdd hr ?_
  intro i hi
  rcases zero_or_succ i with rfl | ⟨j,rfl⟩
  · simp [foundationEnvPush]
  · simp only [foundationEnvPush, nth_adjoin_succ]
    exact (hfree j (by simpa using hi)).symm

end PropSnd.Reflection
