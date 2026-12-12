import PropSnd.Definability.Nonprime

/-! The internal finite-range bounding step of Paper I §4. -/
namespace PropSnd.Definability.Nonprime
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object

variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

/-- Induction through a possibly nonstandard internally finite interval produces
an actual maximum of every arithmetic-definable unary function on that interval.
The empty interval is handled separately. -/
theorem arithmetic_interval_max (f : M → M) [Language.DefinableFunction₁ ℒₒᵣ f]
    (b : M) (hb : 0 < b) :
    ∃ i < b, ∀ j < b, f j ≤ f i := by
  suffices h : ∀ d : M, d = 0 ∨ ∃ i < d, ∀ j < d, f j ≤ f i by
    exact (h b).resolve_left (ne_of_gt hb)
  intro d
  induction d using paInd
  · definability
  case z => exact Or.inl rfl
  case step d ih =>
    apply Or.inr
    rcases ih with rfl | ⟨i, hi, hmax⟩
    · refine ⟨0, by simp, fun j hj => ?_⟩
      have eqn : j = 0 := le_antisymm (lt_succ_iff_le.mp hj) (zero_le _)
      simp [eqn]
    · rcases le_total (f i) (f d) with h | h
      · refine ⟨d, by simp, fun j hj => ?_⟩
        rcases (le_iff_eq_or_lt.mp (lt_succ_iff_le.mp hj)) with rfl | hj'
        · exact le_rfl
        · exact (hmax j hj').trans h
      · refine ⟨i, hi.trans (by simp), fun j hj => ?_⟩
        rcases (le_iff_eq_or_lt.mp (lt_succ_iff_le.mp hj)) with rfl | hj'
        · exact h
        · exact hmax j hj'

/-- Any definable function on a definable nonempty subset of an internal interval
has a maximum on that subset. This allows coded boxes with gaps. -/
theorem arithmetic_bounded_set_max (f : M → M) [Language.DefinableFunction₁ ℒₒᵣ f]
    (P : M → Prop) [Language.DefinablePred ℒₒᵣ P]
    (b : M) (w : M) (hw : w < b) (hPw : P w) :
    ∃ i < b, P i ∧ ∀ j < b, P j → f j ≤ f i := by
  classical
  let g (x : M) := if P x then f x else f w
  haveI : Language.DefinableFunction₁ ℒₒᵣ g := by
    change Language.Definable ℒₒᵣ (fun v : Fin 2 → M => v 0 = g (v 1))
    let c := f w
    apply Language.Definable.of_iff (Q := fun v =>
      (P (v 1) ∧ v 0 = f (v 1)) ∨ (¬P (v 1) ∧ v 0 = c))
    · have hp : Language.Definable ℒₒᵣ (fun v : Fin 2 → M => P (v 1)) := by
        exact (inferInstance : Language.DefinablePred ℒₒᵣ P).retraction (fun _ : Fin 1 => 1)
      have hf : Language.Definable ℒₒᵣ (fun v : Fin 2 → M => v 0 = f (v 1)) := inferInstanceAs (Language.DefinableFunction₁ ℒₒᵣ f)
      have hc : Language.Definable ℒₒᵣ (fun v : Fin 2 → M => v 0 = c) := by definability
      exact (hp.and hf).or (hp.not.and hc)
    · intro v; by_cases h : P (v 1) <;> simp [g, c, h]
  obtain ⟨i, hi, hmax⟩ := arithmetic_interval_max g b ((zero_le _).trans_lt hw)
  by_cases hPi : P i
  · refine ⟨i, hi, hPi, fun j hj hPj => ?_⟩
    simpa [g, hPi, hPj] using hmax j hj
  · refine ⟨w, hw, hPw, fun j hj hPj => ?_⟩
    simpa [g, hPi, hPj] using hmax j hj

/-- The finite-box maximum, for two arguments, by PA pair coding. -/
theorem arithmetic_rectangle_max (f : M → M → M) [Language.DefinableFunction₂ ℒₒᵣ f]
    (b : M) (hb : 0 < b) :
    ∃ i < b, ∃ j < b, ∀ x < b, ∀ y < b, f x y ≤ f i j := by
  let g (z : M) := f (π₁ z) (π₂ z)
  let P (z : M) := π₁ z < b ∧ π₂ z < b
  haveI : Language.DefinableFunction₁ ℒₒᵣ g := by unfold g; definability
  haveI : Language.DefinablePred ℒₒᵣ P := by unfold P; definability
  have bound {x y : M} (hx : x < b) (hy : y < b) : ⟪x,y⟫ < ⟪b,b⟫+1 :=
    lt_succ_iff_le.mpr (pair_le_pair hx.le hy.le)
  obtain ⟨i, _, hi, hmax⟩ := arithmetic_bounded_set_max g P (⟪b,b⟫+1) ⟪0,0⟫
    (bound hb hb) (by simpa [P] using hb)
  refine ⟨π₁ i, hi.1, π₂ i, hi.2, fun x hx y hy => ?_⟩
  simpa [g] using hmax ⟪x,y⟫ (bound hx hy) (by simpa [P] using And.intro hx hy)

end PropSnd.Definability.Nonprime
