import PropSnd.Arithmetic.Induction

namespace PropSnd.Arithmetic
open LO LO.FirstOrder LO.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

noncomputable def factorial (b : V) := Program.factor.eval b

@[simp] theorem factorial_zero : factorial (0 : V) = 1 := by
  unfold factorial Program.factor Program.loop
  change (Program.recN _ _).eval ⟪0, (0 : V)⟫ = _
  rw [Program.eval_rec_zero]; rfl

@[simp] theorem factorial_succ (b : V) : factorial (b+1) = (b+1)*factorial b := by
  unfold factorial Program.factor Program.loop
  change (Program.recN _ _).eval ⟪b+1, (0 : V)⟫ = _
  rw [Program.eval_rec_succ]
  simp [Program.k, Program.acc]

instance : Language.DefinableFunction₁ ℒₒᵣ (factorial (V := V)) := progDef _

theorem factorial_pos (b : V) : 0 < factorial b := by
  induction b using paInd
  · arith_def
  case z => simp
  case step n h => simp [h]

theorem factorial_multiple (b d : V) (pos : 0 < d) (hb : d ≤ b) :
    ∃ t, factorial b = d * t := by
  induction b using paInd
  · arith_def
  case z => exact (not_lt_of_ge hb pos).elim
  case step n ih =>
    rcases lt_or_eq_of_le hb with lt | rfl
    · obtain ⟨t, h⟩ := ih (lt_succ_iff_le.mp lt)
      exact ⟨(n+1)*t, by rw [factorial_succ, h]; ac_rfl⟩
    · exact ⟨factorial n, factorial_succ n⟩

/-- The induction formula is arithmetical whenever P is. Its intended
instance is existence of a coded LK proof with the indicated conclusion. -/
theorem walk {P : V → Prop} [Language.DefinablePred ℒₒᵣ P] (b d t : V)
    (start : P b) (step : ∀ j < t, P (b+d*j) → P (b+d*(j+1))) : P (b+d*t) := by
  have reach : ∀ j : V, j ≤ t → P (b+d*j) := by
    apply paInd
    · arith_def
    · simpa using start
    · intro j ih h
      have lt := succ_le_iff_lt.mp h
      exact step j lt (ih lt.le)
  exact reach t le_rfl

end PropSnd.Arithmetic
