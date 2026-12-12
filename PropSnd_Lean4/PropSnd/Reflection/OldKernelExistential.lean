import PropSnd.Reflection.FoundationTermInstance
import PropSnd.Reflection.NamedSemanticSubst
import PropSnd.Reflection.OldKernelBoolean

namespace PropSnd.Reflection.OldKernel
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
variable {T : V → Prop}

/-- The checker's existential rule with an arbitrary internally coded term.
Choosing its evaluated value is justified semantically, not by identifying
a term with its numeral code, and requires no REG. -/
theorem vectorRead_exs (cl : Clauses T) (ind : ThetaInduction T) {p t : V}
    (hp : IsSemiformula ℒₒᵣ 1 p) (ht : IsTerm ℒₒᵣ t) (e : V) :
    VectorRead T (substs1 ℒₒᵣ t p) e → VectorRead T (^∃ p) e := by
  let r := foundationEnvTerm 0 t
  let g := foundationEnvRename 0 p (foundationEnvFormula (foundationEnvPush 0) p)
  let x := foundationEnvBinder p
  let a := foundationOddEnv e
  have cs := Dof_clauses ((wclauses_num_iff T).mpr cl)
  have htemp : ∀ x' u : V, x' % 4 = 2 → Code.replaceTerm x' u r = r :=
    fun _ u hx => foundationEnvTerm_even_fixed ht (Or.inr hx) u
  have sw : foundationEnvFormula 0 (substs1 ℒₒᵣ t p) = foundationEnvFormula (r ∷ 0) p :=
    foundationEnvFormula_sourceSubsts1 hp ht (by simp) (by intro i hi; simp at hi) htemp
  have sr : Code.replace x r g = foundationEnvFormula (r ∷ 0) p :=
    foundationEnvFormula_instance_tempStable (n := 0) (w := 0) (by simpa using hp) (by simp)
      (fun _ hx u => htemp _ u hx) (by intro i hi; simp at hi) (by intro i hi; simp at hi)
  have safe : SubstSafe r g := by
    intro y hy
    have hy0 : y % 4 ≠ 0 := by
      intro he
      exact hy (foundationEnvTerm_even_fixed ht (Or.inl he) 0)
    change NoBinder y (foundationEnvRename 0 p (foundationEnvFormula (foundationEnvPush 0) p))
    unfold foundationEnvRename
    rw [noBinder_replace]
    exact foundationEnvFormula_nonzeroResidue_noBinder p _ y hp.isUFormula hy0
  intro h
  change Dx (Dof T) (foundationEnvFormula 0 (substs1 ℒₒᵣ t p)) a at h
  rw [sw, ←sr] at h
  change Dx (Dof T) (foundationEnvFormula 0 (^∃ p)) a
  rw [foundationEnvFormula_ex _ hp.isUFormula, Dx_exQ cs]
  exact ⟨tvalE a r, (dx_captureSafe_subst cl ind safe x a).mp h⟩

end PropSnd.Reflection.OldKernel
