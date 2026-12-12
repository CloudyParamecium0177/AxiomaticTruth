import PropSnd.Reflection.FoundationOddEnvironment
import PropSnd.Reflection.OldSequentConcrete

namespace PropSnd.Reflection.OldKernel
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
variable {T : V → Prop}

abbrev VectorRead (T : V → Prop) (p e : V) : Prop :=
  Dx (Dof T) (kernelDecoder p) (foundationOddEnv e)

theorem vectorRead_verum (cl : Clauses T) (e : V) :
    VectorRead T (^⊤ : V) e := by
  have cs := Dof_clauses ((wclauses_num_iff T).mpr cl)
  simp [VectorRead, kernelDecoder, Dx_eqn cs]

theorem vectorRead_and (cl : Clauses T) {p q : V} (hp : IsFormula ℒₒᵣ p)
    (hq : IsFormula ℒₒᵣ q) (e : V) :
    VectorRead T (p ^⋏ q) e ↔ VectorRead T p e ∧ VectorRead T q e := by
  have cs := Dof_clauses ((wclauses_num_iff T).mpr cl)
  simp only [VectorRead, kernelDecoder, foundationEnvFormula_and _ hp.isUFormula hq.isUFormula, Dx_and cs]

theorem vectorRead_or (cl : Clauses T) {p q : V} (hp : IsFormula ℒₒᵣ p)
    (hq : IsFormula ℒₒᵣ q) (e : V) :
    VectorRead T (p ^⋎ q) e ↔ VectorRead T p e ∨ VectorRead T q e := by
  have cs := Dof_clauses ((wclauses_num_iff T).mpr cl)
  simp only [VectorRead, kernelDecoder, foundationEnvFormula_or _ hp.isUFormula hq.isUFormula, Dx_or cs]

end PropSnd.Reflection.OldKernel
