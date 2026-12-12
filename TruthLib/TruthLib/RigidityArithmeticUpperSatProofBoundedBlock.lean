import TruthLib.RigidityArithmeticUpperSatProofPackReverse
import TruthLib.RigidityArithmeticUpperSatProofBoundedRaw

/-! The native PA proof for a homogeneous existential block of any
internal length over an actual bounded matrix and the literal raw
tuple reader. The rank-one result permits nonstandard block length
and nonstandard bounded matrix syntax. It is not unrestricted Sat_a
normalizer disquotation. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 720000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem shiftBy_semisentence_eq {k p : M} (h : (ℒₒᵣ).IsSemisentence k p) (j : M) :
    shiftBy j p = p := by
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ j ih => rw [shiftBy_succ,ih,h.shift_eq]

@[simp] theorem nativeRawBoundedSat_free (p : M) :
    (nativeRawBoundedSat p (Bootstrapping.Semiterm.bvar (0:Fin 1))).free =
      nativeRawBoundedSat p (Bootstrapping.Semiterm.fvar 0) := by
  simp [nativeRawBoundedSat,Bootstrapping.Semiformula.free,
    Bootstrapping.Semiformula.shift_substs,typed_quote_shift,
    Bootstrapping.Semiformula.substs_substs,Matrix.vecHead,Matrix.vecTail]

theorem nativeRawBoundedSat_fvar_val (p u : M) :
    (nativeRawBoundedSat p (Bootstrapping.Semiterm.fvar u : Term M ℒₒᵣ)).val =
      subst ℒₒᵣ ?[^&u,numeral p] (⌜boundedSatisfied.sigma.val⌝ : M) := by
  simp [nativeRawBoundedSat,Sentence.quote_eq,Matrix.vecHead,Matrix.vecTail,
    Bootstrapping.Semiterm.fvar]

theorem nativeRawBoundedSat_fvar_shift (p u : M) :
    (nativeRawBoundedSat p (Bootstrapping.Semiterm.fvar u : Term M ℒₒᵣ)).shift =
      nativeRawBoundedSat p (Bootstrapping.Semiterm.fvar (u+1)) := by
  simp [nativeRawBoundedSat,Bootstrapping.Semiformula.shift_substs,typed_quote_shift,
    Matrix.vecHead,Matrix.vecTail]

theorem nativeRawBoundedSat_fvar_shiftBy (p u j : M) :
    shiftBy j (nativeRawBoundedSat p (Bootstrapping.Semiterm.fvar u : Term M ℒₒᵣ)).val =
      (nativeRawBoundedSat p (Bootstrapping.Semiterm.fvar (u+j) : Term M ℒₒᵣ)).val := by
  induction j using ISigma1.sigma1_succ_induction
  · simp only [nativeRawBoundedSat_fvar_val]
    definability
  case zero => simp
  case succ j ih =>
    rw [shiftBy_succ,ih,←Bootstrapping.Semiformula.val_shift,nativeRawBoundedSat_fvar_shift,add_assoc]

theorem provable_boundedBlock_raw_reverse {k p : M}
    (hp : (ℒₒᵣ).IsSemisentence k p) (hb : IsBounded p) :
    Provable (𝗣𝗔 : ArithmeticTheory)
      (imp ℒₒᵣ (packedRawExistential k
        (nativeRawBoundedSat p (Bootstrapping.Semiterm.bvar (0:Fin 1)))).val (qqExss p k)) := by
  apply provable_pack_raw_exists_reverse hp
  rw [nativeRawBoundedSat_free,nativeRawBoundedSat_fvar_shiftBy,rawPackedMatrix_shiftBy,
    rawPackedMatrix_open,shiftBy_semisentence_eq hp,zero_add]
  have b := tprovable_boundedMatrix_raw (u := k) hp hb
  have h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      nativeRawBoundedSat p (Bootstrapping.Semiterm.fvar k : Term M ℒₒᵣ) 🡒
        rawTupleDec k (assignment k) 🡒 instFormula k p hp.isSemiformula := by
    generalize nativeRawBoundedSat p (Bootstrapping.Semiterm.fvar k : Term M ℒₒᵣ) = Q at b ⊢
    generalize rawTupleDec k (assignment k) = C at b ⊢
    generalize instFormula k p hp.isSemiformula = P at b ⊢
    cl_prover [b]
  simpa only [Bootstrapping.Semiformula.val_imp,rawTupleDec_val,val_assignment,instFormula] using
    tprovable_iff_provable.mp h

theorem tprovable_packedBounded_compared (k p : M) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      packedUnaryExistential k (psatF (Bootstrapping.Semiterm.bvar (0:Fin 1)) p) 🡘
      packedRawExistential k (nativeRawBoundedSat p (Bootstrapping.Semiterm.bvar (0:Fin 1))) := by
  have h := tprovable_decodedExistsCompare k p
  simpa [decodedExistsCompare,packedUnaryExistential,packedRawExistential,rawTupleLenBound,
    psatF,nativeRawBoundedSat,typed_quote_rew_subst,
    Bootstrapping.Semiformula.substs_substs,Matrix.vecHead,Matrix.vecTail,
    Bootstrapping.SemitermVec.q] using h

theorem provable_boundedBlock_raw_forward {k p : M}
    (hp : (ℒₒᵣ).IsSemisentence k p) (hb : IsBounded p) :
    Provable (𝗣𝗔 : ArithmeticTheory)
      (imp ℒₒᵣ (qqExss p k) (packedRawExistential k
        (nativeRawBoundedSat p (Bootstrapping.Semiterm.bvar (0:Fin 1)))).val) := by
  let Q := psatF (Bootstrapping.Semiterm.bvar (V:=M) (L:=ℒₒᵣ) (0:Fin 1)) p
  have hQ : (ℒₒᵣ).IsSemisentence 1 Q.val := by
    apply Language.IsSemisentence.of_shift_eq
    · simpa using Q.isSemiformula
    · have hsh : Q.shift = Q := by
        simp [Q,psatF,Bootstrapping.Semiformula.shift_substs,typed_quote_shift,
          Matrix.vecHead,Matrix.vecTail]
      exact congrArg Bootstrapping.Semiformula.val hsh
  have hI := (tprovable_instFormula_iff (T := (𝗣𝗔 : ArithmeticTheory)) hp.isSemiformula).mpr
    (provable_iff_psat_of_isBounded (T := (𝗣𝗔 : ArithmeticTheory)) (k+p) p hb k le_self_add le_rfl hp)
  have hForward : Provable (𝗣𝗔 : ArithmeticTheory)
      (imp ℒₒᵣ (subst ℒₒᵣ (fvarVec k) p) (Q.subst ![assignment k]).val) := by
    simpa [Q,psatF,instFormula,Bootstrapping.Semiformula.substs_substs,
      Matrix.vecHead,Matrix.vecTail] using tprovable_iff_provable.mp (K_left hI)
  have hPack := provable_pack_exists_forward hp Q hQ hForward
  let P : Formula M ℒₒᵣ := ⟨qqExss p k,IsSemiformula.qqExss (by simpa using hp.isSemiformula)⟩
  have hP : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ P 🡒 packedUnaryExistential k Q :=
    tprovable_iff_provable.mpr hPack
  exact tprovable_iff_provable.mp (C_trans hP (K_left (tprovable_packedBounded_compared k p)))

theorem provable_boundedBlock_raw_iff {k p : M}
    (hp : (ℒₒᵣ).IsSemisentence k p) (hb : IsBounded p) :
    Provable (𝗣𝗔 : ArithmeticTheory)
      (iff ℒₒᵣ (qqExss p k) (packedRawExistential k
        (nativeRawBoundedSat p (Bootstrapping.Semiterm.bvar (0:Fin 1)))).val) := by
  let P : Formula M ℒₒᵣ := ⟨qqExss p k,IsSemiformula.qqExss (by simpa using hp.isSemiformula)⟩
  let Q : Formula M ℒₒᵣ := packedRawExistential k
    (nativeRawBoundedSat p (Bootstrapping.Semiterm.bvar (0:Fin 1)))
  have hF : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ P 🡒 Q :=
    tprovable_iff_provable.mpr (provable_boundedBlock_raw_forward hp hb)
  have hR : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ Q 🡒 P :=
    tprovable_iff_provable.mpr (provable_boundedBlock_raw_reverse hp hb)
  exact tprovable_iff_provable.mp (K_intro hF hR)

end TruthLib.RigidityArithmeticUpper.SatBlock
