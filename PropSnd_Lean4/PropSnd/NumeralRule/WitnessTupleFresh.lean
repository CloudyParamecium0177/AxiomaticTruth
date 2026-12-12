import PropSnd.NumeralRule.WitnessTablePrefix

/-! Freshness of the model-internal variable names required by a
descending existential-tuple fold.  These inequalities concern raw
syntax codes, not standard complexity. -/
namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness
open Code
open private lt_negF lt_allQF from PropSnd.Hilbert.ClosedSubst

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem ex_parts_lt (x m : V) : x < exQ x m ∧ m < exQ x m := by
  have hb : x < allQ x (Code.neg m) :=
    (le_pair_left _ _).trans_lt (by simpa [allQ] using tag_lt ⟪x,Code.neg m⟫ 3 (by decide))
  exact ⟨hb.trans (lt_negF _), (lt_negF _).trans ((lt_allQF _ _).trans (lt_negF _))⟩

/-- Any reserved name above every enumerated sentence code is distinct
from the actual existential binder and absent from the body's free names. -/
theorem reserved_notFree {x m b t : V} (h : exQ x m ≤ b) (ht : b < t) :
    t ≠ x ∧ ¬ FreeIn t m := by
  obtain ⟨hx,hm⟩ := ex_parts_lt x m
  exact ⟨((hx.trans_le h).trans ht).ne.symm,
    fun hf => ((freeIn_lt hf).trans (hm.trans_le h)).not_ge (le_of_lt ht)⟩

/-- Both alternating tuple names and the packaging name are reserved
simultaneously, for any internal source bound. -/
theorem tupleNames {x m b big : V} (h : exQ x m ≤ b) :
    let t := b + big + 1
    let u := t + 1
    let y := u + 1
    (t ≠ x ∧ ¬ FreeIn t m) ∧ (u ≠ x ∧ ¬ FreeIn u m) ∧
      (y ≠ x ∧ ¬ FreeIn y m) ∧ t < u ∧ u < y := by
  dsimp
  have h₀ : b < b+big+1 := (le_self_add : b ≤ b+big).trans_lt (lt_add_one _)
  have h₁ : b+big+1 < b+big+1+1 := lt_add_one _
  have h₂ : b+big+1+1 < b+big+1+1+1 := lt_add_one _
  exact ⟨reserved_notFree h h₀, reserved_notFree h (h₀.trans h₁),
    reserved_notFree h (h₀.trans (h₁.trans h₂)),h₁,h₂⟩

end PropSnd.NumeralRule.WitnessTable
