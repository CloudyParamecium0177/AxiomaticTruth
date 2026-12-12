import TruthLib.RigidityArithmeticUpperSatProofReadInduction
import TruthLib.RigidityArithmeticUpperSatProofReadInstantiate
import TruthLib.RigidityArithmeticUpperSatProofCompilerNative

/-! Arbitrary-rank disquotation for literal Sat instances on arbitrary internally coded arithmetical sentences in a PA model. -/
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

theorem tprovable_reader_all_sentences {a p : M} (hp : (ℒₒᵣ).IsSentence p)
    (hr : sigmaRank (π₁ (π₁ (compile 0 p))) ≤ a) :
    let c := π₁ (compile 0 p)
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (⟨p,hp.isSemiformula⟩ : Formula M ℒₒᵣ) 🡘
      nativeSigmaAt a (π₁ c) (π₂ c) (𝕹 0) := by
  let c := π₁ (compile 0 p)
  have hV : View 0 c := (compile_stateView hp.isSemiformula).1
  have hc : NativeClosedView 0 c := (nativePair_compile hp).1.1
  have hR := (nativeRead_all (n:=0) (m:=π₂ c) (v:=π₁ c) (a:=a) hc hV.2.1 hV.1).1 hr
  have hQ := (nativeRead_iff hc.wrapped.isSemiformula (sigmaNative a)).mp hR
  have hReader : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      (⟨viewCode c,hc.wrapped.isSemiformula⟩ : Formula M ℒₒᵣ) 🡘
        nativeSigmaAt a (π₁ c) (π₂ c) (𝕹 0) := by
    rw [←openedNative_zero]
    exact hQ.specialize (sigmaNative_shift a) (𝕹 0) ⨀ tprovable_decZero
  have hNorm : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (⟨p,hp.isSemiformula⟩ : Formula M ℒₒᵣ) 🡘
      (⟨viewCode c,hc.wrapped.isSemiformula⟩ : Formula M ℒₒᵣ) :=
    tprovable_iff_provable.mpr (provable_native_compile_sentence hp).1
  exact nativeIffChain hNorm hReader

/-- Native object-level disquotation. No external standardness hypothesis
on the cutoff, the sentence, or the length of the proof. -/
theorem provable_sat_all_sentences {a p : M} (hp : (ℒₒᵣ).IsSentence p)
    (hr : sigmaRank (π₁ (π₁ (compile 0 p))) ≤ a) :
    Provable (𝗣𝗔 : ArithmeticTheory) (iff ℒₒᵣ p (satClosedInstance a p).val) := by
  have hFront := tprovable_satClosed_compiled (a:=a) (p:=p) ⟨hp.isSemiformula,hr⟩
  exact tprovable_iff_provable.mp (nativeIffChain (tprovable_reader_all_sentences hp hr)
    (nativeIffSymm hFront))

end TruthLib.RigidityArithmeticUpper.SatBlock
