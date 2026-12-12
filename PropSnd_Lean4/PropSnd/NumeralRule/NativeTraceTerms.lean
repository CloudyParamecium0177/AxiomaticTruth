import PropSnd.NumeralRule.NativeTraceTable

namespace PropSnd.NumeralRule.NativeTrace
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Definability
open ATPortableBounded.GroundTrace
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000


def TT (d t : V) : Prop := IsSemiterm ℒₒᵣ d t ∧ termShift ℒₒᵣ t = t

def FF (d p : V) : Prop := IsSemiformula ℒₒᵣ d p ∧ shift ℒₒᵣ p = p

theorem funcs {k f : V} :
    (ℒₒᵣ).IsFunc k f ↔ (k = 0 ∨ k = 2) ∧ bit f := by
  have h : (ℒₒᵣ).IsFunc k f ↔
      (k = 0 ∧ f = 0) ∨ (k = 0 ∧ f = 1) ∨ (k = 2 ∧ f = 0) ∨ (k = 2 ∧ f = 1) := by
    rw [isFunc_def (L := ℒₒᵣ), func_def_LOR]
    simp
  rw [h,ATPortableBounded.GroundTrace.bit]
  tauto

theorem rels {k j : V} : (ℒₒᵣ).IsRel k j ↔ k = 2 ∧ bit j := by
  have h : (ℒₒᵣ).IsRel k j ↔ (k = 2 ∧ j = 0) ∨ (k = 2 ∧ j = 1) := by
    rw [isRel_def (L := ℒₒᵣ), rel_def_LOR]
    simp
  rw [h,ATPortableBounded.GroundTrace.bit]
  tauto

theorem vec2_cases {d v : V} (hv : IsSemitermVec ℒₒᵣ 2 d v)
    (hs : termShiftVec ℒₒᵣ 2 v = v) : ∃ t u, v = ?[t,u] ∧ TT d t ∧ TT d u := by
  have h (i : V) (hi : i < 2) : TT d (v.[i]) := by
    refine ⟨hv.nth hi,?_⟩
    rw [←nth_termShiftVec hv.isUTerm hi, hs]
  obtain ⟨t,u,e⟩ := eq_doubleton_of_len_eq_two.mp hv.isUTerm.1.symm
  subst v
  exact ⟨t,u,rfl,by simpa using h 0 (by simp),by simpa using h 1 (by simp)⟩

theorem term_cases {d x : V} (h : TT d x) :
    (∃ i, i < d ∧ x = ^#i) ∨ (∃ f, bit f ∧ x = ^func 0 f 0) ∨
    ∃ f t u, bit f ∧ TT d t ∧ TT d u ∧ x = ^func 2 f (?[t,u]) ∧ t < x ∧ u < x := by
  obtain ⟨ht,hs⟩ := h
  rcases (IsSemiterm.case_iff (L:=ℒₒᵣ)).mp ht with ⟨i,hi,rfl⟩ | ⟨i,rfl⟩ | ⟨k,f,v,hf,hv,rfl⟩
  · exact .inl ⟨i,hi,rfl⟩
  · rw [termShift_fvar (L:=ℒₒᵣ),qqFvar_inj] at hs
    exact ((lt_add_one i).ne hs.symm).elim
  · rw [termShift_func hf hv.isUTerm,qqFunc_inj] at hs
    rcases funcs.mp hf with ⟨rfl | rfl,hb⟩
    · obtain rfl := len_zero_iff_eq_nil.mp hv.isUTerm.1.symm
      exact .inr (.inl ⟨f,hb,rfl⟩)
    · obtain ⟨t,u,rfl,ht,hu⟩ := vec2_cases hv hs.2.2
      refine .inr (.inr ⟨f,t,u,hb,ht,hu,rfl,?_,?_⟩)
      · simpa using nth_lt_qqFunc_of_lt (i := 0) (k := 2) (f := f) (v := ?[t,u]) (by simp)
      · simpa using nth_lt_qqFunc_of_lt (i := 1) (k := 2) (f := f) (v := ?[t,u]) (by simp)

end
end PropSnd.NumeralRule.NativeTrace
