import TruthLib.RigidityArithmeticUpperSatProofEmptyRunReader

/-! Arbitrary internal cutoff, arbitrary assignment term, empty prefix. Both readers are compared by an arithmetic induction on accepted PA proofs through all intervening vacuous steps. -/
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

theorem nativeSigmaAt_val (a v m : M) (e : Term M ℒₒᵣ) :
    (nativeSigmaAt a v m e).val = subst ℒₒᵣ ?[numeral v,e.val,numeral m] (sigmaReaderCode a) := by
  simp [nativeSigmaAt,Matrix.vecHead,Matrix.vecTail]

theorem nativePiAt_val (a v m : M) (e : Term M ℒₒᵣ) :
    (nativePiAt a v m e).val = subst ℒₒᵣ ?[numeral v,e.val,numeral m] (piReaderCode a) := by
  simp [nativePiAt,piNative,Matrix.vecHead,Matrix.vecTail]

theorem nativePiAt_zero (v m : M) (e : Term M ℒₒᵣ) :
    nativePiAt 0 v m e = nativeSigmaAt 0 v m e := by
  apply Bootstrapping.Semiformula.ext
  rw [nativePiAt_val,nativeSigmaAt_val,sigmaReader_zero,piReader_zero]

theorem nativeIffChain {P Q R : Formula M ℒₒᵣ}
    (h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ P 🡘 Q)
    (g : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ Q 🡘 R) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ P 🡘 R := by
  cl_prover [h,g]

theorem nativeIffSymm {P Q : Formula M ℒₒᵣ}
    (h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ P 🡘 Q) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ Q 🡘 P := by
  cl_prover [h]

theorem tprovable_empty_readers (a m : M) (e : Term M ℒₒᵣ) :
    ((𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeSigmaAt a 0 m e 🡘 nativeSigmaAt 0 0 m e) ∧
    ((𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativePiAt a 0 m e 🡘 nativeSigmaAt 0 0 m e) := by
  induction a using ISigma1.sigma1_succ_induction
  · simp only [tprovable_iff_provable,Bootstrapping.Semiformula.val_iff,nativeSigmaAt_val,nativePiAt_val]
    unfold sigmaReaderCode piReaderCode readerPair
    definability
  case zero =>
    rw [nativePiAt_zero]
    generalize nativeSigmaAt 0 0 m e = R
    constructor <;> cl_prover
  case succ a ih =>
    exact ⟨nativeIffChain (tprovable_sigmaAt_drop a m e (run_nil 0)) ih.2,
      nativeIffChain (tprovable_piAt_drop a m e (run_nil 1)) ih.1⟩

theorem tprovable_satAt_bounded {n p : M} (hp : IsSemiformula ℒₒᵣ n p) (hb : IsBounded p)
    (a : M) {e : Term M ℒₒᵣ} (he : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeLengthAt n e) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeSatAt a p e 🡘 nativeSigmaAt 0 0 p e := by
  have h := tprovable_nativeSatAt_compiled (sigmaPullback_bounded (a:=a) hp hb) he
  simp only [compile_bounded hp hb,leaf,pi₁_pair,pi₂_pair] at h
  exact nativeIffChain h (tprovable_empty_readers a p e).1

theorem provable_sat_arbitrary_bounded {p : M} (hp : (ℒₒᵣ).IsSentence p)
    (hb : IsBounded p) (a : M) :
    Provable (𝗣𝗔 : ArithmeticTheory) (iff ℒₒᵣ p (satClosedInstance a p).val) := by
  have h (b : M) : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      satClosedInstance b p 🡘 nativeSigmaAt b 0 p (𝕹 0) := by
    simpa only [compile_bounded hp.isSemiformula hb,leaf,pi₁_pair,pi₂_pair] using
      tprovable_satClosed_compiled (sigmaPullback_bounded (a:=b) hp.isSemiformula hb)
  have h0 := nativeIffChain (tprovable_sat_zero_bounded_biconditional hp hb) (h 0)
  have ha := nativeIffChain (h a) (tprovable_empty_readers a p (𝕹 0)).1
  exact tprovable_iff_provable.mp (nativeIffChain h0 (nativeIffSymm ha))

end TruthLib.RigidityArithmeticUpper.SatBlock
