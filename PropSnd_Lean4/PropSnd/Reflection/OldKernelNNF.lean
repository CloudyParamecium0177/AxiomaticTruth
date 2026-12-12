import PropSnd.Reflection.FoundationNNFFull
import PropSnd.Reflection.OldKernelBoolean

namespace PropSnd.Reflection.OldKernel
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
variable {T : V → Prop}

/-- The complement rule for arbitrary internal formulas of the actual old PA
checker, with no regularity assumption on its original truth predicate. -/
theorem vectorRead_neg (cl : Clauses T) (ind : ThetaInduction T) {p : V}
    (hp : IsFormula ℒₒᵣ p) (e : V) :
    VectorRead T (Bootstrapping.neg ℒₒᵣ p) e ↔ ¬VectorRead T p e :=
  foundationNNF_semantic cl ind hp (foundationOddEnv e)

end PropSnd.Reflection.OldKernel
