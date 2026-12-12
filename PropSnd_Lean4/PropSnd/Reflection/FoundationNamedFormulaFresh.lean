import PropSnd.Witness.FixedFormula
import PropSnd.Reflection.FoundationNamedFormulaTransport
import PropSnd.Reflection.FoundationFreshRename

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem maxMul_left (u v x : V) (h : (max u v+1)*4 < x) : u*4 < x := by
  have hm : max u v ≤ max u v+1 := le_self_add
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_trans (le_max_left u v) hm) (by simp)) h

private theorem maxMul_right (u v x : V) (h : (max u v+1)*4 < x) : v*4 < x := by
  have hm : max u v ≤ max u v+1 := le_self_add
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_trans (le_max_right u v) hm) (by simp)) h

private theorem succMul_left (u x : V) (h : (u+1)*4 < x) : u*4 < x := by
  have hm : u ≤ u+1 := le_self_add
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm (by simp)) h

set_option maxHeartbeats 2000000 in
/-- A name above the height bound is absent from every decoded binder,
including the fixed private order guard. Arbitrary environment terms may
contain the name as a free variable. -/
theorem foundationEnvFormula_noBinder :
    ∀ p n w x : V, IsSemiformula ℒₒᵣ n p → formulaComplexity ℒₒᵣ p * 4 < x →
      NoBinder x (foundationEnvFormula w p) := by
  apply paStrong
  · arith_def
  intro p ih n w x hp hx
  have hzero : (0 : V) ≠ x :=
    (lt_of_le_of_lt (zero_le _) hx).ne
  rcases (IsSemiformula.case_iff (L := ℒₒᵣ)).mp hp with
    (⟨k,R,a,hR,ha,rfl⟩ | ⟨k,R,a,hR,ha,rfl⟩ | rfl | rfl |
     ⟨b,c,hb,hc,rfl⟩ | ⟨b,c,hb,hc,rfl⟩ | ⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩)
  · rw [foundationEnvFormula_rel _ hR ha.isUTerm]
    by_cases h : R = 0 <;> simp [h,guardLess,Code.exQ,hzero]
  · rw [foundationEnvFormula_nrel _ hR ha.isUTerm]
    by_cases h : R = 0 <;> simp [h,guardLess,Code.exQ,hzero]
  · simp
  · simp
  · rw [foundationEnvFormula_and _ hb.isUFormula hc.isUFormula, noBinder_and]
    rw [formulaComplexity_and hb.isUFormula hc.isUFormula] at hx
    exact ⟨ih _ (by simp) n w x hb (maxMul_left _ _ _ hx),
      ih _ (by simp) n w x hc (maxMul_right _ _ _ hx)⟩
  · rw [foundationEnvFormula_or _ hb.isUFormula hc.isUFormula]
    change NoBinder x (Code.neg (Code.and (Code.neg (foundationEnvFormula w b))
      (Code.neg (foundationEnvFormula w c))))
    simp only [noBinder_neg,noBinder_and]
    rw [formulaComplexity_or hb.isUFormula hc.isUFormula] at hx
    exact ⟨ih _ (by simp) n w x hb (maxMul_left _ _ _ hx),
      ih _ (by simp) n w x hc (maxMul_right _ _ _ hx)⟩
  · rw [foundationEnvFormula_all _ hb.isUFormula, noBinder_all]
    rw [formulaComplexity_all hb.isUFormula] at hx
    refine ⟨(show foundationEnvBinder b < x from hx).ne, ?_⟩
    unfold foundationEnvRename
    rw [noBinder_replace]
    exact ih _ (by simp) (n+1) (foundationEnvPush w) x hb
      (succMul_left _ _ hx)
  · rw [foundationEnvFormula_ex _ hb.isUFormula]
    simp only [Code.exQ,noBinder_neg,noBinder_all]
    rw [formulaComplexity_ex hb.isUFormula] at hx
    refine ⟨(show foundationEnvBinder b < x from hx).ne, ?_⟩
    unfold foundationEnvRename
    rw [noBinder_replace]
    exact ih _ (by simp) (n+1) (foundationEnvPush w) x hb
      (succMul_left _ _ hx)

set_option maxHeartbeats 2000000 in
/-- Free-name freshness at a sufficiently high final binder name, assuming
that the supplied environment itself avoids that name. -/
theorem foundationEnvFormula_fresh :
    ∀ p n w x : V, IsSemiformula ℒₒᵣ n p → formulaComplexity ℒₒᵣ p * 4 < x →
      x % 4 = 0 → (∀ i, x ≠ i*2+1) →
      (∀ i < n, Code.replaceTerm x 0 w.[i] = w.[i]) →
      Code.replace x 0 (foundationEnvFormula w p) = foundationEnvFormula w p := by
  apply paStrong
  · arith_def
  intro p ih n w x hp hx hmod hodd hentry
  have hzero : (0 : V) ≠ x := (lt_of_le_of_lt (zero_le _) hx).ne
  have htNe : foundationEnvTemp w ≠ x := by
    intro he
    have hm := foundationEnvTemp_mod w
    rw [he, hmod] at hm
    exact (by simp : (0:V) ≠ 2) hm
  have hpush : ∀ i < n+1, Code.replaceTerm x 0 (foundationEnvPush w).[i] =
      (foundationEnvPush w).[i] := by
    intro i hi
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · simp [foundationEnvPush,htNe]
    · simp only [foundationEnvPush,nth_adjoin_succ]
      exact hentry j (by simpa using hi)
  have atom : ∀ {k R a : V}, (ℒₒᵣ).IsRel k R → IsSemitermVec ℒₒᵣ k n a →
      ∀ i < 2, Code.replaceTerm x 0 (foundationEnvTerm w a.[i]) = foundationEnvTerm w a.[i] := by
    intro k R a hR ha i hi
    have hk : k = 2 := (LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isRel_iff_LOR.mp hR).elim And.left And.left
    exact (foundationEnvTerm_replace_of_entries (ha.nth (hk ▸ hi))
      (fun i hi => (hentry i hi).symm) hodd).symm
  have comm (c a : V) (hc : foundationEnvBinder c ≠ x) :
      Code.replace x 0 (foundationEnvRename w c a) =
        foundationEnvRename w c (Code.replace x 0 a) := by
    unfold foundationEnvRename
    exact commute_formula htNe.symm (Code.sub_zero _ _) (by simp [hc]) a
  rcases (IsSemiformula.case_iff (L := ℒₒᵣ)).mp hp with
    (⟨k,R,a,hR,ha,rfl⟩ | ⟨k,R,a,hR,ha,rfl⟩ | rfl | rfl |
     ⟨b,c,hb,hc,rfl⟩ | ⟨b,c,hb,hc,rfl⟩ | ⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩)
  · rw [foundationEnvFormula_rel _ hR ha.isUTerm]
    have h0 := atom hR ha 0 (by simp)
    have h1 := atom hR ha 1 (by simp)
    by_cases h : R = 0 <;> simp [h, guardLess_subst hzero,h0,h1]
  · rw [foundationEnvFormula_nrel _ hR ha.isUTerm]
    have h0 := atom hR ha 0 (by simp)
    have h1 := atom hR ha 1 (by simp)
    by_cases h : R = 0 <;> simp [h, guardLess_subst hzero,h0,h1]
  · simp
  · simp
  · rw [foundationEnvFormula_and _ hb.isUFormula hc.isUFormula,Code.sub_and]
    rw [formulaComplexity_and hb.isUFormula hc.isUFormula] at hx
    rw [ih _ (by simp) n w x hb (maxMul_left _ _ _ hx) hmod hodd hentry,
      ih _ (by simp) n w x hc (maxMul_right _ _ _ hx) hmod hodd hentry]
  · rw [foundationEnvFormula_or _ hb.isUFormula hc.isUFormula,Code.sub_or]
    rw [formulaComplexity_or hb.isUFormula hc.isUFormula] at hx
    rw [ih _ (by simp) n w x hb (maxMul_left _ _ _ hx) hmod hodd hentry,
      ih _ (by simp) n w x hc (maxMul_right _ _ _ hx) hmod hodd hentry]
  · rw [foundationEnvFormula_all _ hb.isUFormula, Code.sub_allQ]
    rw [formulaComplexity_all hb.isUFormula] at hx
    have hname := (show foundationEnvBinder b < x from hx).ne
    rw [if_neg hname,comm _ _ hname]
    rw [ih _ (by simp) (n+1) (foundationEnvPush w) x hb
      (succMul_left _ _ hx) hmod hodd hpush]
  · rw [foundationEnvFormula_ex _ hb.isUFormula, sub_ex]
    rw [formulaComplexity_ex hb.isUFormula] at hx
    have hname := (show foundationEnvBinder b < x from hx).ne
    rw [if_neg hname,comm _ _ hname]
    rw [ih _ (by simp) (n+1) (foundationEnvPush w) x hb
      (succMul_left _ _ hx) hmod hodd hpush]

/-- Exact instantiation of the named body produced by the decoder. The
tail environment avoids this binder name and its temporary placeholder. -/
theorem foundationEnvFormula_instance {p w n r : V}
    (hp : IsSemiformula ℒₒᵣ (n+1) p) (hw : len w = n) (hr : Code.ClosedTerm r)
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
  have hodd : ∀ i : V, foundationEnvBinder p ≠ i*2+1 := by
    intro i he
    have hh : foundationEnvBinder p % 2 = 0 := by
      unfold foundationEnvBinder
      rw [show (4:V) = 2*2 by exact_mod_cast (by decide : (4:Nat) = 2*2), ←mul_assoc]
      simp
    rw [he, mod_mul_add_of_lt i 2 (by simp : (1:V) < 2)] at hh
    exact (by simp : (1:V) ≠ 0) hh
  have hentries : ∀ i < n+1, Code.replaceTerm (foundationEnvBinder p) 0
      (foundationEnvPush w).[i] = (foundationEnvPush w).[i] := by
    intro i hi
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · simp [foundationEnvPush,htempNe]
    · simp only [foundationEnvPush,nth_adjoin_succ]
      exact hfinal j (by simpa using hi)
  unfold foundationEnvRename
  rw [freshRename_cancel _
    (foundationEnvFormula_noBinder p (n+1) (foundationEnvPush w) _ hp hlt)
    (foundationEnvFormula_fresh p (n+1) (foundationEnvPush w) _ hp hlt hbMod hodd hentries)]
  exact (foundationEnvFormula_push_replace hp hw hr htemp).symm

/-- Literal binder update gives the quantifier clause directly for the
original numeral truth predicate, under the stated sentence-legality check. -/
theorem foundationEnvFormula_all_truth {T : V → Prop}
    (cl : PropSnd.Witness.WClauses PropSnd.Witness.Wnum T) {p w n : V}
    (hp : IsSemiformula ℒₒᵣ (n+1) p) (hw : len w = n)
    (hclosed : ∀ i < n, Code.ClosedTerm w.[i])
    (hs : Code.Sent (foundationEnvFormula w (^∀ p))) :
    T (foundationEnvFormula w (^∀ p)) ↔ ∀ a : V, T (foundationEnvFormula (Code.num a ∷ w) p) := by
  rw [foundationEnvFormula_all w hp.isUFormula] at hs ⊢
  rw [(PropSnd.Witness.wclauses_num_iff T).mp cl |>.allQ _ _ hs]
  apply forall_congr'
  intro a
  rw [foundationEnvFormula_instance hp hw (Code.num_closed a)
    (fun i hi => hclosed i hi _ _) (fun i hi => hclosed i hi _ _)]

/-- The same exact update in the existential case. -/
theorem foundationEnvFormula_ex_truth {T : V → Prop}
    (cl : PropSnd.Witness.WClauses PropSnd.Witness.Wnum T) {p w n : V}
    (hp : IsSemiformula ℒₒᵣ (n+1) p) (hw : len w = n)
    (hclosed : ∀ i < n, Code.ClosedTerm w.[i])
    (hs : Code.Sent (foundationEnvFormula w (^∃ p))) :
    T (foundationEnvFormula w (^∃ p)) ↔ ∃ a : V, T (foundationEnvFormula (Code.num a ∷ w) p) := by
  rw [foundationEnvFormula_ex w hp.isUFormula] at hs ⊢
  rw [cl.truth_exQ PropSnd.Witness.witnessClass_num hs]
  constructor
  · rintro ⟨t, ⟨a,rfl⟩, h⟩
    exact ⟨a, (foundationEnvFormula_instance hp hw (Code.num_closed a)
      (fun i hi => hclosed i hi _ _) (fun i hi => hclosed i hi _ _)) ▸ h⟩
  · rintro ⟨a,h⟩
    exact ⟨Code.num a, ⟨a,rfl⟩, (foundationEnvFormula_instance hp hw (Code.num_closed a)
      (fun i hi => hclosed i hi _ _) (fun i hi => hclosed i hi _ _)).symm ▸ h⟩

end PropSnd.Reflection
