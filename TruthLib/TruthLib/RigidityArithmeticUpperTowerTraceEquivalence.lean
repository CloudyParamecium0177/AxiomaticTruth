import TruthLib.RigidityArithmeticUpperTowerTables

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic
open ATPortableBounded
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The exponential bound is an ordinary parameter of the induction
formula. Its proof does not require exponentiation as a term former. -/
theorem codes_of_bounded_induction {T : M → Prop} (h : PredBoundedInduction T) :
    LocallyCoded T :=
  TruthLib.Arithmetic.LocalCoding.codes_of_bounded_induction h

theorem coded_iff_bounded_induction (T : M → Prop) :
    LocallyCoded T ↔ PredBoundedInduction T :=
  TruthLib.Arithmetic.LocalCoding.coded_iff_bounded_induction T

/-- The actual native checker on arbitrary internal conclusions;
no extra coded-trace or global-reflection assumption. -/
theorem NativeCT0.reflects {T : M → Prop} (h : NativeCT0 T) {p : M}
    (hp : (ℒₒᵣ).IsSentence p) (pr : Provable 𝗣𝗔 p) : T p :=
  FirstOrderReflection.PA_reflects_of_regular_trace
    (traceInduction_of_locallyCoded (codes_of_bounded_induction h.induction))
    h.clauses h.negate h.regular₁ hp pr

end TruthLib.RigidityArithmeticUpper.Tower
