import TruthLib.RigidityArithmeticUpperSatProofReadInvariant

/-! Base of the prefix induction at all ambient arities and all cutoffs. The object proof uses actual raw decoding and the upstream bounded disquotation theorem with a shifted assignment term. -/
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

private noncomputable def baseReadLaw : ArithmeticSemisentence 2 :=
  “e m. !boundedSatisfied.sigma.val e m ↔ !baseReader 0 e m”

private theorem eval_baseReadLaw (s : Fin 2 → M) : M ⊧/s baseReadLaw := by
  have hb (e m : M) : (M ⊧/![e,m] boundedSatisfied.sigma.val) ↔ BoundedSatisfied e m :=
    (BoundedSatisfied.defined (V:=M)).iff_delta_sigma
  simp [baseReadLaw,LogicalConnective.Prop.iff_eq,Matrix.comp_vecCons'',hb,eval_baseReader]

theorem tprovable_rawBase (m : M) (e : Term M ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeRawBoundedSat m e 🡘 nativeSigmaAt 0 0 m e := by
  have h := tprovable_subst_of_PA_models (F:=baseReadLaw)
    (fun _ _ _ s => eval_baseReadLaw s) (![e,𝕹 m] : Bootstrapping.SemitermVec M ℒₒᵣ 2 0)
  have hh : sigmaNative (0:M) = (⌜baseReader⌝ : Bootstrapping.Semiformula M ℒₒᵣ 3) := by
    apply Bootstrapping.Semiformula.ext
    exact (sigmaReader_zero (M:=M)).trans (Sentence.quote_eq baseReader)
  change (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeRawBoundedSat m e 🡘
    (sigmaNative (0:M)).subst ![𝕹 0,e,𝕹 m]
  rw [hh]
  simpa [nativeRawBoundedSat,baseReadLaw,typed_quote_rew_subst,
    Bootstrapping.Semiformula.substs_substs,Matrix.vecHead,Matrix.vecTail] using h

private theorem readBaseChain {A P Q R G : Formula M ℒₒᵣ}
    (h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ A 🡘 P)
    (g : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ G 🡒 (P 🡘 Q))
    (i : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ Q 🡘 R) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ G 🡒 (A 🡘 R) := by
  cl_prover [h,g,i]

theorem typedRead_base {n m : M} (hp : (ℒₒᵣ).IsSemisentence n m) (hb : IsBounded m) :
    TypedRead n 0 m (openedNative hp.isSemiformula) (sigmaNative 0) := by
  have hI := (tprovable_instFormula_iff (T := (𝗣𝗔 : ArithmeticTheory)) hp.isSemiformula).mpr
    (provable_iff_psat_of_isBounded (T := (𝗣𝗔 : ArithmeticTheory)) (n+m) m hb n le_self_add le_rfl hp)
  have hP : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (openedNative hp.isSemiformula).shift 🡘
      psatF (assignment n).shift m := by
    simpa [openedNative,instFormula,psatF,Bootstrapping.Semiformula.shift_substs,typed_quote_shift,
      Matrix.vecHead,Matrix.vecTail] using TProof.shift! hI
  exact readBaseChain hP (tprovable_rawBoundedCompare 0 m (assignment n).shift)
    (tprovable_rawBase m (freshZero M))

theorem nativeRead_empty {n m : M} (hp : (ℒₒᵣ).IsSemisentence n m) (hb : IsBounded m) (a : M) :
    NativeRead n m 0 m (sigmaReaderCode a) ∧ NativeRead n m 0 m (piReaderCode a) := by
  have h := typedRead_base hp hb
  have hE := tprovable_empty_readers a m (freshZero M)
  exact ⟨(nativeRead_iff hp.isSemiformula (sigmaNative a)).mpr (h.replace (nativeIffSymm hE.1)),
    (nativeRead_iff hp.isSemiformula (piNative a)).mpr (h.replace (nativeIffSymm hE.2))⟩

end TruthLib.RigidityArithmeticUpper.SatBlock
