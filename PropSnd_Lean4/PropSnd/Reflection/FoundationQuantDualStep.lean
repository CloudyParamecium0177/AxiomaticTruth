import PropSnd.Reflection.FoundationNamedFormulaFinal
import PropSnd.Witness.SatInterp

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- The old temporary naming class is excluded from the externally selected
actual binder environment. This is a property of codes, not of truth. -/
def FinalNamedSlots (w : V) : Prop :=
  ∀ i < len w, ∃ x, x % 4 = 0 ∧ w.[i] = Code.variableTerm x

theorem finalNamedSlots_push {w x : V} (hw : FinalNamedSlots w) (hx : x % 4 = 0) :
    FinalNamedSlots (Code.variableTerm x ∷ w) := by
  intro i hi
  rcases zero_or_succ i with rfl | ⟨j,rfl⟩
  · exact ⟨x, hx, by simp⟩
  · simpa using hw j (by simpa using hi)

private theorem finalNamedSlots_tempFixed {w : V} (hw : FinalNamedSlots w)
    (r : V) : ∀ i < len w, Code.replaceTerm (foundationEnvTemp w) r w.[i] = w.[i] := by
  intro i hi
  obtain ⟨x,hx,he⟩ := hw i hi
  have hne : x ≠ foundationEnvTemp w := by
    intro heq
    rw [heq, foundationEnvTemp_mod] at hx
    exact (by simp : (2:V) ≠ 0) hx
  simp [he,hne]

@[simp] theorem foundationEnvBinder_neg {p : V} (hp : IsUFormula ℒₒᵣ p) :
    foundationEnvBinder (Bootstrapping.neg ℒₒᵣ p) = foundationEnvBinder p := by
  simp [foundationEnvBinder, formulaComplexity_neg hp]

/-- With a common binder name, the forall/existential duality reduces to
the same child's pointwise duality at environments extended by that name.
The child can have arbitrary internal logical complexity. -/
theorem foundationNNF_all_step {D : V → V → Prop} (cs : CSClauses D) {p w e : V}
    (hp : IsSemiformula ℒₒᵣ (len w+1) p) (hw : FinalNamedSlots w)
    (ih : ∀ e', Dx D
      (foundationEnvFormula (Code.variableTerm (foundationEnvBinder p) ∷ w)
        (Bootstrapping.neg ℒₒᵣ p)) e' ↔
      ¬Dx D (foundationEnvFormula (Code.variableTerm (foundationEnvBinder p) ∷ w) p) e') :
    Dx D (foundationEnvFormula w (Bootstrapping.neg ℒₒᵣ (^∀ p))) e ↔
      ¬Dx D (foundationEnvFormula w (^∀ p)) e := by
  rw [neg_all hp.isUFormula, foundationEnvFormula_ex _ hp.neg.isUFormula,
    foundationEnvFormula_all _ hp.isUFormula,
    foundationEnvFormula_rename_final hp.neg rfl (finalNamedSlots_tempFixed hw _),
    foundationEnvFormula_rename_final hp rfl (finalNamedSlots_tempFixed hw _),
    foundationEnvBinder_neg hp.isUFormula, Dx_exQ cs, Dx_allQ cs]
  simp only [ih]
  exact (not_forall).symm

theorem foundationNNF_ex_step {D : V → V → Prop} (cs : CSClauses D) {p w e : V}
    (hp : IsSemiformula ℒₒᵣ (len w+1) p) (hw : FinalNamedSlots w)
    (ih : ∀ e', Dx D
      (foundationEnvFormula (Code.variableTerm (foundationEnvBinder p) ∷ w)
        (Bootstrapping.neg ℒₒᵣ p)) e' ↔
      ¬Dx D (foundationEnvFormula (Code.variableTerm (foundationEnvBinder p) ∷ w) p) e') :
    Dx D (foundationEnvFormula w (Bootstrapping.neg ℒₒᵣ (^∃ p))) e ↔
      ¬Dx D (foundationEnvFormula w (^∃ p)) e := by
  rw [neg_ex hp.isUFormula, foundationEnvFormula_all _ hp.neg.isUFormula,
    foundationEnvFormula_ex _ hp.isUFormula,
    foundationEnvFormula_rename_final hp.neg rfl (finalNamedSlots_tempFixed hw _),
    foundationEnvFormula_rename_final hp rfl (finalNamedSlots_tempFixed hw _),
    foundationEnvBinder_neg hp.isUFormula, Dx_allQ cs, Dx_exQ cs]
  simp only [ih, not_exists]

end PropSnd.Reflection
