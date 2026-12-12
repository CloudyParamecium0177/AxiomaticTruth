import PropSnd.Reflection.FoundationFormulaScope
import PropSnd.Reflection.FoundationNamedTermSubst

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem atomAvoid {w name t : V} (ht : IsUTerm ℒₒᵣ t)
    (h : ∀ i, IsSemiterm ℒₒᵣ i t → ∀ j < i, Code.replaceTerm name 0 w.[j] = w.[j])
    (hodd : ∀ i, name ≠ i*2+1) :
    Code.replaceTerm name 0 (foundationEnvTerm w t) = foundationEnvTerm w t := by
  have hs : IsSemiterm ℒₒᵣ (termBV ℒₒᵣ t) t :=
    (IsSemiterm.def (L := ℒₒᵣ)).mpr ⟨ht, le_rfl⟩
  exact (foundationEnvTerm_replace_of_entries hs (fun i hi => (h _ hs i hi).symm) hodd).symm

set_option maxHeartbeats 3500000 in
/-- Except for names already supplied in the bound environment, all free
names of a decoded formula are odd. Temporary names disappear at their
own binder and are not observable among the free variables. -/
theorem foundationEnvFormula_nonfree :
    ∀ p : V, IsUFormula ℒₒᵣ p → ∀ w x : V, (∀ i, x ≠ i*2+1) →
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
  · intro w x hodd he
    have hs : k = 2 :=
      (LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isRel_iff_LOR.mp hR).elim And.left And.left
    have hl := atomAvoid (hv.nth (by simp [hs] : (0:V) < k)) (fun _ _ i _ => he i) hodd
    have hr := atomAvoid (hv.nth (by simp [hs] : (1:V) < k)) (fun _ _ i _ => he i) hodd
    rw [foundationEnvFormula_rel _ hR hv]
    by_cases h : R = 0
    · simp [h,hl,hr]
    · by_cases h0 : (0:V) = x
      · subst x; simp [h,guardLess,Code.exQ]
      · simp only [h,if_false,guardLess_subst h0,hl,hr]
  · intro w x hodd he
    have hs : k = 2 :=
      (LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isRel_iff_LOR.mp hR).elim And.left And.left
    have hl := atomAvoid (hv.nth (by simp [hs] : (0:V) < k)) (fun _ _ i _ => he i) hodd
    have hr := atomAvoid (hv.nth (by simp [hs] : (1:V) < k)) (fun _ _ i _ => he i) hodd
    rw [foundationEnvFormula_nrel _ hR hv, Code.sub_neg]
    by_cases h : R = 0
    · simp [h,hl,hr]
    · by_cases h0 : (0:V) = x
      · subst x; simp [h,guardLess,Code.exQ]
      · simp only [h,if_false,guardLess_subst h0,hl,hr]
  · intro w x _ _; simp
  · intro w x _ _; simp
  · intro w x hodd he
    rw [foundationEnvFormula_and w hleft hq, Code.sub_and,
      ih p (lt_K!_left p q) hleft w x hodd he, ih q (lt_K!_right p q) hq w x hodd he]
  · intro w x hodd he
    rw [foundationEnvFormula_or w hleft hq, Code.sub_or,
      ih p (lt_or_left p q) hleft w x hodd he, ih q (lt_or_right p q) hq w x hodd he]
  · intro w x hodd he
    rw [foundationEnvFormula_all w hbody, Code.sub_allQ]
    by_cases hxy : foundationEnvBinder p = x
    · simp [hxy]
    · rw [if_neg hxy]
      congr 1
      unfold foundationEnvRename
      by_cases hx : foundationEnvTemp w = x
      · rw [hx, compose_formula, Code.sub_variableTerm, if_neg hxy]
      · have he' : ∀ i, Code.replaceTerm x 0 (foundationEnvPush w).[i] = (foundationEnvPush w).[i] := by
          intro i
          rcases zero_or_succ i with rfl | ⟨i,rfl⟩
          · simp [foundationEnvPush,hx]
          · simpa [foundationEnvPush] using he i
        rw [commute_formula (Ne.symm hx) (Code.sub_zero _ _) (by simp [hxy]),
          ih p (by simp) hbody _ _ hodd he']
  · intro w x hodd he
    rw [foundationEnvFormula_ex w hbody, sub_ex]
    by_cases hxy : foundationEnvBinder p = x
    · simp [hxy]
    · rw [if_neg hxy]
      congr 1
      unfold foundationEnvRename
      by_cases hx : foundationEnvTemp w = x
      · rw [hx, compose_formula, Code.sub_variableTerm, if_neg hxy]
      · have he' : ∀ i, Code.replaceTerm x 0 (foundationEnvPush w).[i] = (foundationEnvPush w).[i] := by
          intro i
          rcases zero_or_succ i with rfl | ⟨i,rfl⟩
          · simp [foundationEnvPush,hx]
          · simpa [foundationEnvPush] using he i
        rw [commute_formula (Ne.symm hx) (Code.sub_zero _ _) (by simp [hxy]),
          ih p (by simp) hbody _ _ hodd he']

open private subFormulaTest from PropSnd.Arithmetic.Legality

theorem foundationEnvFormula_nil_free_odd {p x : V} (hp : IsUFormula ℒₒᵣ p)
    (hx : FreeIn x (foundationEnvFormula 0 p)) : ∃ i, x = i*2+1 := by
  classical
  by_contra h
  push_neg at h
  exact ((PropSnd.Witness.freeIn_iff_zero _ _).mp hx)
    (foundationEnvFormula_nonfree p hp 0 x h (by intro i; simp))

end PropSnd.Reflection
