import PropSnd.NumeralRule.WitnessTablePrefix
import PropSnd.Hilbert.Rules

/-! Read the actual signed decisions and sparse numeral witnesses in the
literal arithmetic update. Induction is arithmetic over the scan length,
not over an external enumeration of the rows. -/
namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert
open Code
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

local instance : Language.DefinableFunction₃ ℒₒᵣ (scanSteps (V := V)) := by
  unfold scanSteps
  arith_def

def hasEntry (s a : V) : Prop := ∃ i < len s, nth s i = a

private instance : Language.Definable (ℒₒᵣ : Language) (fun x : Fin 2 → V => hasEntry (x 0) (x 1)) := by
  unfold hasEntry
  arith_def

private theorem has_old {s a : V} (c : V) : hasEntry s a → hasEntry (concat s c) a := by
  rintro ⟨i,hi,h⟩
  refine ⟨i,by rw [len_concat]; exact hi.trans (lt_add_one _),?_⟩
  rwa [concat_nth_lt _ _ hi]

private theorem has_new (s a : V) : hasEntry (concat s a) a := by
  exact ⟨len s, by rw [len_concat]; exact lt_add_one _, concat_nth_len s a⟩

private theorem sign_survives (k v a : V) :
    ∀ n m, m ≤ n → hasEntry (π₁ (scanSteps k v m)) a →
      hasEntry (π₁ (scanSteps k v n)) a := by
  apply paInd
  · arith_def
  · intro m hm h
    rwa [show m = 0 from le_antisymm hm (zero_le m)] at h
  · intro n ih m hm h
    rcases lt_or_eq_of_le hm with hlt|rfl
    · have h := ih m (lt_succ_iff_le.mp hlt) h
      rw [scanSteps_recurrence]
      split
      · split
        · split <;> simp only [pi₁_pair] <;> exact has_old _ h
        · simp only [pi₁_pair]
          exact has_old _ h
      · exact h
    · exact h

private theorem witness_survives (k v a : V) :
    ∀ n m, m ≤ n → hasEntry (π₁ (π₂ (scanSteps k v m))) a →
      hasEntry (π₁ (π₂ (scanSteps k v n))) a := by
  apply paInd
  · arith_def
  · intro m hm h
    rwa [show m = 0 from le_antisymm hm (zero_le m)] at h
  · intro n ih m hm h
    rcases lt_or_eq_of_le hm with hlt|rfl
    · have h := ih m (lt_succ_iff_le.mp hlt) h
      rw [scanSteps_recurrence]
      split
      · split
        · split
          · simp only [pi₁_pair,pi₂_pair]
            exact has_old _ h
          · simpa only [pi₁_pair,pi₂_pair] using h
        · simpa only [pi₁_pair,pi₂_pair] using h
      · exact h
    · exact h

private theorem has_left {s a : V} (w : V) :
    hasEntry s a → hasEntry (appendPart s w (len w)) a := by
  rintro ⟨i,hi,h⟩
  refine ⟨i,by rw [len_append]; exact hi.trans_le le_self_add,?_⟩
  rwa [appendPart_left _ _ _ _ hi]

private theorem has_right {w a : V} (s : V) :
    hasEntry w a → hasEntry (appendPart s w (len w)) a := by
  rintro ⟨i,hi,h⟩
  refine ⟨len s+i,by rw [len_append]; exact add_lt_add_left hi _,?_⟩
  rwa [appendPart_right _ _ _ _ hi]

noncomputable def bit (v i : V) : V :=
  (signBit (.fst .arg) (.snd .arg)).eval ⟪π₁ v,i⟫

theorem update_contains_sign (k b v i : V) (hi : i ≤ b) (hs : Sent i) :
    hasEntry (updateP.eval ⟪k,⟪b,v⟫⟫) (if bit v i = 1 then i else Code.neg i) := by
  rw [updateP_eval]
  apply has_left
  apply sign_survives k v _ (b+1) (i+1) (by simpa using hi)
  rw [scanSteps_recurrence,if_pos hs]
  unfold bit
  split
  · split <;> simp only [pi₁_pair] <;> exact has_new _ _
  · simp only [pi₁_pair]
    exact has_new _ _

noncomputable def witnessIndex (k v i : V) : V := π₂ (π₂ (scanSteps k v i))

theorem update_contains_witness (k b v i x q : V) (hi : i ≤ b) (hs : Sent i)
    (h : i = exQ x q) (hp : bit v i = 1) :
    hasEntry (updateP.eval ⟪k,⟪b,v⟫⟫)
      (replace x (num (nth (π₂ v) (witnessIndex k v i))) q) := by
  rw [updateP_eval]
  apply has_right
  apply witness_survives k v _ (b+1) (i+1) (by simpa using hi)
  have tag := (exTagP_exact i).mpr ⟨x,q,h⟩
  have parts : (exNameP .arg).eval i = x ∧ (exMatrixP .arg).eval i = q := h.symm ▸ exTagP_parts x q
  unfold bit at hp
  rw [scanSteps_recurrence,if_pos hs,if_pos hp,if_pos tag]
  simp only [pi₁_pair,pi₂_pair,parts.1,parts.2,witnessIndex]
  exact has_new _ _

local instance : Language.DefinableFunction₃ ℒₒᵣ (witnessIndex (V := V)) := by
  unfold witnessIndex
  arith_def

private theorem witnessIndex_step (k v i : V) :
    witnessIndex k v i ≤ witnessIndex k v (i+1) := by
  unfold witnessIndex
  rw [scanSteps_recurrence]
  split
  · split
    · split <;> simp only [pi₂_pair]
      · exact le_of_lt (lt_add_one _)
      · exact le_rfl
    · simp only [pi₂_pair]
      exact le_rfl
  · exact le_rfl

private theorem witnessIndex_mono (k v : V) :
    ∀ n i, i ≤ n → witnessIndex k v i ≤ witnessIndex k v n := by
  apply paInd
  · arith_def
  · intro i hi
    rw [le_antisymm hi (zero_le i)]
  · intro n ih i hi
    rcases lt_or_eq_of_le hi with h|rfl
    · exact (ih i (lt_succ_iff_le.mp h)).trans (witnessIndex_step k v n)
    · exact le_rfl

/-- The compiler has not read beyond the supplied sparse witness vector:
validity forces each positive existential to have a genuine indexed entry. -/
theorem witnessIndex_valid (k b v i x q : V) (hi : i ≤ b) (hs : Sent i)
    (h : i = exQ x q) (hp : bit v i = 1) (hv : validP.eval ⟪k,⟪b,v⟫⟫ = 1) :
    witnessIndex k v i < len (π₂ v) := by
  have valid := (validP_character k b v).mp hv
  rw [valid.2.2]
  change witnessIndex k v i < witnessIndex k v (b+1)
  have m := witnessIndex_mono k v (b+1) (i+1) (by simpa using hi)
  have tag := (exTagP_exact i).mpr ⟨x,q,h⟩
  unfold witnessIndex at m ⊢
  unfold bit at hp
  rw [scanSteps_recurrence,if_pos hs,if_pos hp,if_pos tag] at m
  simp only [pi₂_pair] at m
  exact (lt_add_one _).trans_le m

end PropSnd.NumeralRule.WitnessTable
