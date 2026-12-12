import TruthLib.RigidityCompactReflectionStages
import TruthLib.RigidityArithmeticUpperCutNumeration
import TruthLib.RigidityArithmeticUpperCutDerivation

namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open TruthLib.RigidityFullReflection
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (T : ArithmeticTheory) [T.Δ₁]

/-- Source numeration of the lower arithmetic theory is preserved by the
literal reflective Cut successor. -/
theorem lower_axiom_cutSuccessor (hT : ∀ p ∈ T.Δ₁Class (V := M), (ℒₒᵣ).IsSentence p)
    {p : M} (hp : p ∈ T.Δ₁Class) :
    p ∈ (cutBase (fullNext T)).Δ₁Class := by
  change p ∈ (cutLift (fullNext T) ∪ 𝗘𝗤 L).Δ₁Class
  exact Theory.Δ₁Class.mem_union.mpr <| Or.inl <| (cutLift_mem_iff (fullNext T)).mpr
    ⟨(fullNextClass_exact T _).mpr (Or.inl hp), old_sentence (hT p hp)⟩

/-- Each actual internally coded lower derivation is accepted with
literally the same root code by the reflective Cut successor. -/
theorem lower_derivation_cutSuccessor (hT : ∀ p ∈ T.Δ₁Class (V := M), (ℒₒᵣ).IsSentence p)
    {d : M} (hd : Derivation T d) : Derivation (cutBase (fullNext T)) d :=
  old_derivation T (cutBase (fullNext T))
    (fun _ hp => lower_axiom_cutSuccessor T hT hp) hd

end TruthLib.RigidityArithmeticUpper.CutLanguage
