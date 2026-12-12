import PropSnd.Reflection.FoundationTermScope
import PropSnd.Reflection.FoundationNamedFormulaEnv
import PropSnd.Reflection.InductionAxiom
import PropSnd.Arithmetic.Truth

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem belowLarge {t p l name : V}
    (h : t ≤ p) (hx : (p+l+1)*4 ≤ name) : t*2+1 < name := by
  have h1 : t*2 ≤ p*2 := mul_le_mul_of_nonneg_right h (zero_le _)
  have h2 : p*2 ≤ (p+l)*4 :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast (by decide : (2:ℕ) ≤ 4)) (zero_le p)).trans
      (mul_le_mul_of_nonneg_right (le_self_add : p ≤ p+l) (zero_le _))
  exact (lt_of_le_of_lt (add_le_add_right (h1.trans h2) 1)
    (by simp [add_mul])).trans_le hx

private theorem childBudget {p q w x : V} (hp : q < p)
    (hx : (p + len w + 1)*4 ≤ x) :
    (q + len (foundationEnvPush w) + 1)*4 ≤ x := by
  simp only [foundationEnvPush, len_adjoin]
  apply le_trans _ hx
  apply mul_le_mul_of_nonneg_right _ (zero_le _)
  have hqp := succ_le_iff_lt.mpr hp
  simpa [add_assoc, add_comm, add_left_comm] using add_le_add_right (add_le_add_right hqp (len w)) 1

set_option maxHeartbeats 3500000 in
/-- Arithmetic bound on *all free names* of the named decoder. The input
formula and its bound environment may both be nonstandard. -/
theorem foundationEnvFormula_above :
    ∀ p : V, IsUFormula ℒₒᵣ p → ∀ w x : V, (p+len w+1)*4 ≤ x →
      (∀ i, Code.replaceTerm x 0 w.[i] = w.[i]) →
      Code.replace x 0 (foundationEnvFormula w p) = foundationEnvFormula w p := by
  apply paStrong
  · haveI : 𝚺₁-Function₂ (foundationEnvFormula : V → V → V) := foundationEnvFormula_definable
    haveI : 𝚺₁-Predicate (IsUFormula ℒₒᵣ : V → Prop) := (IsUFormula.definable (L := ℒₒᵣ) (V := V)).of_delta
    arith_def
  intro p ih hp
  rcases IsUFormula.case hp with
    ⟨k,R,v,hR,hv,rfl⟩ | ⟨k,R,v,hR,hv,rfl⟩ | rfl | rfl |
    ⟨p,q,hleft,hq,rfl⟩ | ⟨p,q,hleft,hq,rfl⟩ | ⟨p,hbody,rfl⟩ | ⟨p,hbody,rfl⟩
  · intro w x hx he
    have hs : k = 2 :=
      (LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isRel_iff_LOR.mp hR).elim And.left And.left
    have h0 : (0 : V) < k := by simp [hs]
    have h1 : (1 : V) < k := by simp [hs]
    have hl := foundationEnvTerm_above he v.[0] (hv.nth h0)
      (belowLarge (nth_lt_qqRel_of_lt (k := k) (r := R) (hv.lh ▸ h0)).le hx)
    have hr := foundationEnvTerm_above he v.[1] (hv.nth h1)
      (belowLarge (nth_lt_qqRel_of_lt (k := k) (r := R) (hv.lh ▸ h1)).le hx)
    rw [foundationEnvFormula_rel _ hR hv]
    by_cases h : R = 0
    · simp [h, hl, hr]
    · have nz : (0 : V) ≠ x := ne_of_lt (lt_of_le_of_lt (zero_le _) (belowLarge (t := 0) (zero_le _) hx))
      simp only [h, if_false, guardLess_subst nz,hl,hr]
  · intro w x hx he
    have hs : k = 2 :=
      (LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isRel_iff_LOR.mp hR).elim And.left And.left
    have h0 : (0 : V) < k := by simp [hs]
    have h1 : (1 : V) < k := by simp [hs]
    have hl := foundationEnvTerm_above he v.[0] (hv.nth h0)
      (belowLarge (nth_lt_qqNRel_of_lt (k := k) (r := R) (hv.lh ▸ h0)).le hx)
    have hr := foundationEnvTerm_above he v.[1] (hv.nth h1)
      (belowLarge (nth_lt_qqNRel_of_lt (k := k) (r := R) (hv.lh ▸ h1)).le hx)
    rw [foundationEnvFormula_nrel _ hR hv, Code.sub_neg]
    by_cases h : R = 0
    · simp [h, hl, hr]
    · have nz : (0 : V) ≠ x := ne_of_lt (lt_of_le_of_lt (zero_le _) (belowLarge (t := 0) (zero_le _) hx))
      simp only [h, if_false, guardLess_subst nz,hl,hr]
  · intro w x _ _; simp
  · intro w x _ _; simp
  · intro w x hx he
    rw [foundationEnvFormula_and w hleft hq, Code.sub_and]
    have budget {a : V} (ha : a ≤ p ^⋏ q) : (a+len w+1)*4 ≤ x :=
      (mul_le_mul_of_nonneg_right (add_le_add_right (add_le_add_right ha _) _) (zero_le _)).trans hx
    rw [ih p (lt_K!_left p q) hleft _ _ (budget (lt_K!_left p q).le) he, ih q (lt_K!_right p q) hq _ _ (budget (lt_K!_right p q).le) he]
  · intro w x hx he
    rw [foundationEnvFormula_or w hleft hq, Code.sub_or]
    have budget {a : V} (ha : a ≤ p ^⋎ q) : (a+len w+1)*4 ≤ x :=
      (mul_le_mul_of_nonneg_right (add_le_add_right (add_le_add_right ha _) _) (zero_le _)).trans hx
    rw [ih p (lt_or_left p q) hleft _ _ (budget (lt_or_left p q).le) he, ih q (lt_or_right p q) hq _ _ (budget (lt_or_right p q).le) he]
  · intro w x hx he
    rw [foundationEnvFormula_all w hbody, Code.sub_allQ]
    by_cases hxy : foundationEnvBinder p = x
    · simp [hxy]
    · have small : foundationEnvTemp w < x := by
        unfold foundationEnvTemp
        apply lt_of_lt_of_le _ hx
        calc 4 * len w + 2 < 4 * len w + 4 := add_lt_add_left (by exact_mod_cast (by decide : (2:ℕ)<4)) _
          _ = (len w+1)*4 := by rw [add_mul]; simp [mul_comm]
          _ ≤ ((^∀ p : V)+len w+1)*4 := by
            apply mul_le_mul_of_nonneg_right _ (zero_le _)
            exact add_le_add_right (le_add_self : len w ≤ (^∀ p : V)+len w) 1
      have he' : ∀ i, Code.replaceTerm x 0 (foundationEnvPush w).[i] = (foundationEnvPush w).[i] := by
        intro i
        rcases zero_or_succ i with rfl | ⟨i,rfl⟩
        · simp [foundationEnvPush, ne_of_lt small]
        · simpa [foundationEnvPush] using he i
      rw [if_neg hxy]
      congr 1
      unfold foundationEnvRename
      rw [commute_formula (ne_of_gt small) (Code.sub_zero _ _) (by simp [hxy]),
        ih p (by simp) hbody _ _ (childBudget (q := p) (by simp) hx) he']
  · intro w x hx he
    rw [foundationEnvFormula_ex w hbody, sub_ex]
    by_cases hxy : foundationEnvBinder p = x
    · simp [hxy]
    · have small : foundationEnvTemp w < x := by
        unfold foundationEnvTemp
        apply lt_of_lt_of_le _ hx
        calc 4 * len w + 2 < 4 * len w + 4 := add_lt_add_left (by exact_mod_cast (by decide : (2:ℕ)<4)) _
          _ = (len w+1)*4 := by rw [add_mul]; simp [mul_comm]
          _ ≤ ((^∃ p : V)+len w+1)*4 := by
            apply mul_le_mul_of_nonneg_right _ (zero_le _)
            exact add_le_add_right (le_add_self : len w ≤ (^∃ p : V)+len w) 1
      have he' : ∀ i, Code.replaceTerm x 0 (foundationEnvPush w).[i] = (foundationEnvPush w).[i] := by
        intro i
        rcases zero_or_succ i with rfl | ⟨i,rfl⟩
        · simp [foundationEnvPush, ne_of_lt small]
        · simpa [foundationEnvPush] using he i
      rw [if_neg hxy]
      congr 1
      unfold foundationEnvRename
      rw [commute_formula (ne_of_gt small) (Code.sub_zero _ _) (by simp [hxy]),
        ih p (by simp) hbody _ _ (childBudget (q := p) (by simp) hx) he']

open private subFormulaTest from PropSnd.Arithmetic.Legality

/-- The closed-source semiformula decoder has all its free named variables
strictly below this explicit arithmetic code bound. Here "closed-source"
means no unbound de Bruijn slots; free variables can still occur. -/
theorem foundationEnvFormula_scope {p g : V} (hp : IsUFormula ℒₒᵣ p)
    (hg : (p+1)*4 ≤ g) : ∀ x r, g ≤ x →
      Code.replace x r (foundationEnvFormula 0 p) = foundationEnvFormula 0 p := by
  intro x r hx
  have h := foundationEnvFormula_above p hp 0 x (by simpa using hg.trans hx)
    (by intro i; simp)
  exact subFormulaTest _ _ _ (Or.inl h)

end PropSnd.Reflection
