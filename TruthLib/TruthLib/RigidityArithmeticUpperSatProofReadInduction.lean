import TruthLib.RigidityArithmeticUpperSatProofReadRange

/-! Disquotation in native PA for arbitrary internal prefix words, ambient arities and sufficient internal cutoffs. Both reader polarities are handled together by Σ₁ induction. -/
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

theorem readRange_all {N m : M} (hm : (ℒₒᵣ).IsSemisentence N m) (hb:IsBounded m) (A v:M) :
    ReadRange N A m v := by
  induction v using adjoin_ISigma1.sigma1_succ_induction
  · unfold ReadRange NativeRead sigmaReaderCode piReaderCode readerPair
    definability
  case nil =>
    intro _ n _ hn a _
    have he : n=N := by simpa using hn
    subst n
    rw [wrap_nil]
    exact ⟨fun _ => (nativeRead_empty hm hb a).1,fun _ => (nativeRead_empty hm hb a).2⟩
  case adjoin b v ih =>
    intro hv
    rcases ((bits_adjoin _ _).mp hv).1 with rfl | rfl
    · exact ih.addSigma hm hv
    · exact ih.addPi hm hv

theorem nativeRead_all {n m v a:M} (hm : (ℒₒᵣ).IsSemisentence (n+len v) m) (hb:IsBounded m) (hv:Bits v) :
    (sigmaRank v≤a → NativeRead n (wrap v m) v m (sigmaReaderCode a)) ∧
    (piRank v≤a → NativeRead n (wrap v m) v m (piReaderCode a)) := by
  have h := readRange_all hm hb a v hv n le_self_add rfl a le_rfl
  rwa [sigmaRank_flip hv] at h

end TruthLib.RigidityArithmeticUpper.SatBlock
