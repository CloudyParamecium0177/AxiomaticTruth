import PropSnd.NumeralRule.FinitePAProofSound
import PropSnd.Reflection.PAReadout

/-! Global reflection for actual internal PA+K proof codes, evaluated with
the original named truth predicate. Each added axiom is supplied at its
actual decoded truth value, and no PA+K-proof validity premise is assumed. -/
namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Arithmetic PropSnd.Arithmetic.Object
open PropSnd.Reflection PropSnd.Reflection.OldKernel
open PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
noncomputable section
local instance paDeltaReflection : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- A listed nonformula cannot be read at an axiom leaf of a legal
sequent. Thus values of T on its putative closures need not be supplied. -/
theorem finite_PA_reflection_of_legal {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    {k p : V} (extra : ∀ a, IsFormula ℒₒᵣ a → Listed k a → ∀ e, T (kernelCloseInstance a e))
    (hp : Provable k p) (e : V) : T (kernelCloseInstance p e) :=
  PA_reflection_of_step cl ind (D := Derivation k)
    (X := fun a => a ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class ∨ Listed k a)
    (fun h => finite_step h) (fun a ha h => h.imp_right (extra a ha)) hp e

/-- Original CT₀ formulation, including arbitrary internal K and e. -/
theorem finite_PA_global_reflection {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0)
    {k p : V} (extra : ∀ a, Listed k a → ∀ e, T (kernelCloseInstance a e))
    (hp : Provable k p) (e : V) : T (kernelCloseInstance p e) :=
  finite_PA_reflection_of_legal (extractClauses T (ct.models_set (Cbase_sub_CT0 (Or.inr rfl))))
    (theta_of_CT0 ct) (fun a _ => extra a) hp e

end
end PropSnd.NumeralRule.FinitePAProof
