import PropSnd.Reflection.FoundationInductionBody

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness
open PropSnd.Hilbert.PAInductionRecognizer
open scoped LO.FirstOrder.Arithmetic
open Code
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

@[simp] theorem fvarVec_len_internal : ∀ m : V, len (fvarVec m) = m := by
  apply paInd
  · arith_def
  · simp
  · intro m ih
    rw [fvarVec_succ, len_concat, ih]

theorem fvarVec_nth_internal : ∀ m i : V, i < m → (fvarVec m).[i] = ^&i := by
  apply paInd
  · arith_def
  · intro i hi; simp at hi
  · intro m ih i hi
    rw [fvarVec_succ]
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with h | rfl
    · rw [concat_nth_lt _ _ (by simpa using h), ih i h]
    · exact concat_nth_len' _ _ (fvarVec_len_internal _)

private def reopenTermP : Program :=
  .varTerm (.plus (.times Program.k (Program.constant 2)) .one)

noncomputable def reopenedSlots (m : V) : V := Program.tab reopenTermP m 0

@[simp] theorem reopenedSlots_len (m : V) : len (reopenedSlots m) = m := by simp [reopenedSlots]

theorem reopenedSlots_nth {m i : V} (hi : i < m) :
    (reopenedSlots m).[i] = variableTerm (i*2+1) := by
  rw [reopenedSlots, Program.tab_entry _ _ _ _ hi]
  simp [reopenTermP, Program.k, Program.varTerm, Program.tag, Code.variableTerm]

private theorem mod_odd_not_temp {x i : V} (hx : x % 4 = 2) : x ≠ i*2+1 := by
  intro h
  have hx' : x % 2 = 0 := by
    have he := div_add_mod x (4:V)
    rw [hx] at he
    rw [← he, show (4:V) = 2*2 by exact_mod_cast (by decide : (4:ℕ) = 2*2)]
    rw [mul_comm (2*2) (x / (2*2)), ←mul_assoc]
    simp
  rw [h, mod_mul_add_of_lt _ 2 (by simp)] at hx'
  simp at hx'

theorem reopenedSlots_tempStable (m : V) : FinalBoundEnv m (reopenedSlots m) := by
  intro i hi x r hx
  rw [reopenedSlots_nth hi]
  simp [Ne.symm (mod_odd_not_temp (i := i) hx)]

/-- Opening the actual de Bruijn prefix by the recognizer is literal
decoding with odd placeholder names, even for nonstandard prefix length. -/
theorem foundation_fvarVec_literal {b m : V} (hb : IsSemiformula ℒₒᵣ m b) :
    foundationEnvFormula 0 (subst ℒₒᵣ (fvarVec m) b) =
      foundationEnvFormula (reopenedSlots m) b := by
  have hv : IsSemitermVec ℒₒᵣ m 0 (fvarVec m) := by
    apply (IsSemitermVec.iff (L := ℒₒᵣ)).mpr
    refine ⟨fvarVec_len_internal _, ?_⟩
    intro i hi
    rw [fvarVec_nth_internal _ _ hi]
    simp
  apply foundationEnvFormula_sourceSubst b m 0 (reopenedSlots m) 0 (fvarVec m) hb hv
    (reopenedSlots_len _) (by simp) (reopenedSlots_tempStable _) (by intro i hi; simp at hi)
  intro i hi
  rw [fvarVec_nth_internal _ _ hi, foundationEnvTerm_fvar, reopenedSlots_nth hi]

/-- The opened body tested by the actual classifier is true at every
environment, as witnessed by the odd placeholders. -/
theorem foundation_recognized_matrix_truth {T : V → Prop} (cl : Clauses T)
    (ind : ThetaInduction T) {b m k : V} (hb : IsSemiformula ℒₒᵣ m b)
    (hk : IsSemiformula ℒₒᵣ 1 k) (he : subst ℒₒᵣ (fvarVec m) b = indBody k) (e : V) :
    Dx (Dof T) (foundationEnvFormula (reopenedSlots m) b) e := by
  rw [← foundation_fvarVec_literal hb, he]
  exact foundationIndBody_truth cl ind hk e

end PropSnd.Reflection
