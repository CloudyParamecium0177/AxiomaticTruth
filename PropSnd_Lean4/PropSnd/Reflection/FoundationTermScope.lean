import PropSnd.Reflection.FoundationEnvTerms

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem oddBoundMono {a b : V} (h : a ≤ b) :
    a*2+1 ≤ b*2+1 :=
  add_le_add_right (mul_le_mul_of_nonneg_right h (zero_le (2:V))) 1

set_option maxHeartbeats 1500000 in
/-- A free-variable name above the source term-code bound cannot appear in
a decoded term if its entire bound environment already avoids that name. -/
theorem foundationEnvTerm_above {w name r : V}
    (henv : ∀ i, Code.replaceTerm name r w.[i] = w.[i]) :
    ∀ t : V, IsUTerm ℒₒᵣ t → t*2+1 < name →
      Code.replaceTerm name r (foundationEnvTerm w t) = foundationEnvTerm w t := by
  apply paStrong
  · haveI : 𝚺₁-Function₂ (foundationEnvTerm : V → V → V) := foundationEnvTerm_definable
    haveI : 𝚺₁-Predicate (IsUTerm ℒₒᵣ : V → Prop) := (IsUTerm.definable (L := ℒₒᵣ) (V := V)).of_delta
    arith_def
  intro t ih ht hlarge
  rcases IsUTerm.case ht with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨k,f,v,hf,hv,rfl⟩
  · simpa only [foundationEnvTerm_bvar] using henv i
  · have h : i*2+1 ≠ name :=
      ne_of_lt (lt_of_le_of_lt (oddBoundMono (var_lt_qqFvar i).le) hlarge)
    simp only [foundationEnvTerm_fvar, Code.sub_variableTerm, if_neg h]
  · rw [foundationEnvTerm_arity hf hv]
    by_cases hk : k = 0
    · by_cases he : f = 0
      · simp [hk,he]
      · have h2 : Code.replaceTerm name r (2 : V) = 2 := by
          simpa [Code.succ] using Code.sub_succ name r (0 : V)
        simp [hk,he,h2]
    · have hs : k = 2 := by
        rcases LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isFunc_iff_LOR.mp hf with h | h | h | h
        · exact (hk h.1).elim
        · exact (hk h.1).elim
        · exact h.1
        · exact h.1
      have h0 : (0 : V) < k := by simp [hs]
      have h1 : (1 : V) < k := by simp [hs]
      have hl := nth_lt_qqFunc_of_lt (k := k) (f := f) (hv.lh ▸ h0)
      have hr := nth_lt_qqFunc_of_lt (k := k) (f := f) (hv.lh ▸ h1)
      have e0 := ih (v.[0]) hl (hv.nth h0) (lt_of_le_of_lt (oddBoundMono hl.le) hlarge)
      have e1 := ih (v.[1]) hr (hv.nth h1) (lt_of_le_of_lt (oddBoundMono hr.le) hlarge)
      by_cases h : f = 0 <;> simp [hk,h,e0,e1]

end PropSnd.Reflection
