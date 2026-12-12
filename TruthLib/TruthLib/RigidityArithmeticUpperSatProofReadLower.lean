import TruthLib.RigidityArithmeticUpperSatProofReadSentences
import TruthLib.RigidityArithmeticUpperSatNativeCodeTransport

/-! Exact lower-checker disquotation, including the reverse certificate for each support member of the cutoff global reflection formula. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 550000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem satUnary_subst_closed (a p : M) :
    (satUnary a).subst ![𝕹 p] = satClosedInstance a p := by
  simp [satUnary,satSwapTwo,satClosedInstance,Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead,Matrix.vecTail]

variable (T : ArithmeticTheory) [T.Δ₁]
variable (hT : ∀ p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class (V := M), p ∈ T.Δ₁Class)

include hT in
theorem tprovable_satUnary_all_sentences {a p : M} (hp : (ℒₒᵣ).IsSentence p)
    (hr : sigmaRank (π₁ (π₁ (compile 0 p))) ≤ a) :
    T.internalize M ⊢ (⟨p,hp.isSemiformula⟩ : Formula M ℒₒᵣ) 🡘 (satUnary a).subst ![𝕹 p] := by
  rw [satUnary_subst_closed]
  apply tprovable_iff_provable.mpr
  exact (Derivable.of_ss (fun {_} h => hT _ h) (provable_sat_all_sentences hp hr).toDerivable).toProvable

include hT in
theorem tprovable_satUnary_reverse {a p : M} (hp : (ℒₒᵣ).IsSentence p)
    (hr : SigmaPullback a 0 p) :
    T.internalize M ⊢ (satUnary a).subst ![𝕹 p] 🡒 (⟨p,hp.isSemiformula⟩ : Formula M ℒₒᵣ) := by
  have h := tprovable_satUnary_all_sentences T hT hp hr.2
  generalize ((satUnary a).subst (m:=0) ![𝕹 p]) = Q at h ⊢
  generalize (⟨p,hp.isSemiformula⟩ : Formula M ℒₒᵣ) = A at h ⊢
  cl_prover [h]

end TruthLib.RigidityArithmeticUpper.SatBlock
