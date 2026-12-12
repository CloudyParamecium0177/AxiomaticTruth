import TruthLib.RigidityArithmeticUpperSatProofReadFrame
import TruthLib.RigidityArithmeticUpperSatProofReadSentences
import TruthLib.RigidityArithmeticUpperSatProofAssignmentLength

/-! Every internal arity and sufficient cutoff: the object-level disquotation formula under the exact arithmetic graph of tuple decoding. -/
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

private noncomputable def decodedLengthLaw : ArithmeticSemisentence 3 :=
  “n e t. !assignmentLengthDef.val n t → !decGraph.val e t → !lenDef.val n e”

theorem tprovable_nativeDecode_length_of (n : M) (e t : Term M ℒₒᵣ)
    (ht : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      (⌜assignmentLengthDef.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst ![𝕹 n,t]) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeDecode e t 🡒 nativeLengthAt n e := by
  have h := tprovable_subst_of_PA_models (F:=decodedLengthLaw)
    (by
      intro W _ _ v
      simp [decodedLengthLaw,LogicalConnective.Prop.arrow_eq,Matrix.comp_vecCons'']
      grind)
    (![𝕹 n,e,t] : Bootstrapping.SemitermVec M ℒₒᵣ 3 0)
  have h' : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (⌜assignmentLengthDef.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst ![𝕹 n,t] 🡒
      nativeDecode e t 🡒 nativeLengthAt n e := by
    simpa [decodedLengthLaw,nativeLengthAt,nativeDecode,
      typed_quote_rew_subst,Bootstrapping.Semiformula.substs_substs,Matrix.vecHead,Matrix.vecTail] using h
  exact h' ⨀ ht

theorem tprovable_nativeDecode_length (n : M) (e : Term M ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeDecode e (assignment n) 🡒 nativeLengthAt n e :=
  tprovable_nativeDecode_length_of n e _ (tprovable_nativeAssignmentLength n)

theorem open_compose {D A B C E F : Formula M ℒₒᵣ}
    (h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ A 🡘 B)
    (r : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ D 🡒 (B 🡘 C))
    (g : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ D 🡒 E)
    (j : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ E 🡒 (F 🡘 C)) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ D 🡒 (A 🡘 F) := by
  cl_prover [h,r,g,j]

/-- All internal source arities, formula codes, cutoffs, and terms supplied
for the raw assignment. The decoding premise is *inside* the PA proof. -/
theorem tprovable_sat_all_arities {a n p : M} (hp : (ℒₒᵣ).IsSemisentence n p)
    (hr : SigmaPullback a n p) (e : Term M ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeDecode e (assignment n) 🡒
      (openedNative hp.isSemiformula 🡘 nativeSatAt a p e) := by
  let c := π₁ (compile n p)
  have hV : View n c := (compile_stateView hp.isSemiformula).1
  have hc : NativeClosedView n c := (nativePair_compile hp).1.1
  have hR := (nativeRead_all (n:=n) (m:=π₂ c) (v:=π₁ c) (a:=a) hc hV.2.1 hV.1).1 hr.2
  have hQ := (nativeRead_iff hc.wrapped.isSemiformula (sigmaNative a)).mp hR
  have hNorm := (nativeOpenIff_typed hp.isSemiformula hc.wrapped.isSemiformula).mp
    (provable_native_compile_both hp).1
  exact open_compose hNorm (hQ.specialize (sigmaNative_shift a) e)
    (Entailment.C_trans (tprovable_nativeDecode_length n e) (tprovable_frontAt_length hr e))
    (tprovable_nativeSatAt_reader_imp a p (π₁ c) (π₂ c) e)

theorem provable_sat_all_arities {a n p : M} (hp : (ℒₒᵣ).IsSemisentence n p)
    (hr : SigmaPullback a n p) (e : Term M ℒₒᵣ) :
    Provable (𝗣𝗔 : ArithmeticTheory)
      (imp ℒₒᵣ (subst ℒₒᵣ ?[e.val,assignmentCode n] (⌜decGraph.val⌝ : M))
        (iff ℒₒᵣ (subst ℒₒᵣ (fvarVec n) p) (subst ℒₒᵣ ?[numeral p,e.val] (satCode a)))) := by
  have h := tprovable_iff_provable.mp (tprovable_sat_all_arities hp hr e)
  rw [Sentence.quote_eq decGraph.val]
  simpa [nativeDecode,openedNative,nativeSatAt,satSemiformula_val,Matrix.vecHead,Matrix.vecTail] using h

end TruthLib.RigidityArithmeticUpper.SatBlock
