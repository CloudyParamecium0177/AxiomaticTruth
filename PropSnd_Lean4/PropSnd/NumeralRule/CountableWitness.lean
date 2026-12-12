import PropSnd.Reflection.FoundationTruthChart

/-! The bounded truth-induction overspill used in the existence construction,
rather than a claim about recursive saturation of an arbitrary PA model. -/
namespace PropSnd.NumeralRule.CountableWitness
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Reflection

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def Nonstandard (b : V) : Prop := ∀ n : ℕ, (n : V) < b

/-- Only the compiler for arithmetic sentence codes is arithmetically
definable; the induced truth test need not be. -/
theorem codeOverspill {T : V → Prop} (ind : ThetaInduction T)
    (code : V → V) [Language.DefinableFunction₁ ℒₒᵣ code] (b : V)
    (hb : Nonstandard b) (hstd : ∀ n : ℕ, T (code (n : V))) :
    ∃ i ≤ b, Nonstandard i ∧ T (code i) := by
  classical
  by_contra! h
  have standard_code {i : V} (hi : i ≤ b) (ht : T (code i)) :
      ∃ n : ℕ, i = (n : V) := by
    obtain ⟨n, hn⟩ := not_forall.mp (fun ha => h i hi ha ht)
    have hi' : i ≤ (n : V) := le_of_not_gt hn
    have aux : ∀ n : ℕ, ∀ x : V, x ≤ (n : V) → ∃ k : ℕ, x = (k : V) := by
      intro n
      induction n with
      | zero =>
          intro x hx
          exact ⟨0, le_antisymm hx (by simp)⟩
      | succ n ih =>
          intro x hx
          rw [Nat.cast_succ] at hx
          rcases lt_or_eq_of_le hx with hlt | he
          · exact ih x (lt_succ_iff_le.mp hlt)
          · exact ⟨n+1, by simpa using he⟩
    exact aux n i hi'
  have all := definable_truth_trace ind code (b+1) (by
    intro i hi ih
    by_cases hz : i = 0
    · simpa [hz] using hstd 0
    · obtain ⟨k, rfl⟩ := (zero_or_succ i).resolve_left hz
      have hk : k < k+1 := lt_add_one _
      obtain ⟨m, rfl⟩ := standard_code (le_of_lt (hk.trans_le (lt_succ_iff_le.mp hi))) (ih k hk)
      simpa [Nat.cast_succ] using hstd (m+1))
  exact h b le_rfl hb (all b (lt_add_one _))

/-- Extract one witness for the full externally standard sequence of rows.
The last premise is the precise *internal* disquotation obligation for
the generated existential conjunction; it is not a recursive-saturation
assumption. -/
theorem realizeStandardRows {T : V → Prop} (ind : ThetaInduction T)
    (code : V → V) [Language.DefinableFunction₁ ℒₒᵣ code] (b : V)
    (hb : Nonstandard b) (row : ℕ → V → Prop)
    (finite : ∀ n : ℕ, T (code (n : V)))
    (readWitness : ∀ j, T (code j) →
      ∃ v, ∀ i : ℕ, (i : V) ≤ j → row i v) :
    ∃ v, ∀ i : ℕ, row i v := by
  obtain ⟨j, _, hj, hT⟩ := codeOverspill ind code b hb finite
  obtain ⟨v,hv⟩ := readWitness j hT
  exact ⟨v, fun i => hv i (le_of_lt (hj i))⟩

end PropSnd.NumeralRule.CountableWitness
