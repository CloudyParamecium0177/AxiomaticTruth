import TruthLib.RigidityArithmeticUpperSatProofBoundAssignment
import TruthLib.RigidityArithmeticUpperSatProofAssignmentLength
import AlphaCentauri.Bootstrapping.Proof.UniversalClosure
import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.QuantifierBlock

/-! The genuine block-length PA certificate after closing the actual
assignment term's entire internally long binder block. This checks
both witness packing and capture; its input is an internal M integer.
It does not claim that the packing theorem already compiles Sat_a. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def boundAssignmentLengthCode (k : M) : M :=
  subst ℒₒᵣ ?[numeral k,boundAssignmentCode k] (⌜assignmentLengthDef.val⌝ : M)

theorem boundAssignmentLengthCode_closed (k : M) :
    (ℒₒᵣ).IsSemisentence k (boundAssignmentLengthCode k) := by
  unfold boundAssignmentLengthCode
  have ht := boundAssignmentCode_closed k
  have hu : IsSemiterm ℒₒᵣ k (numeral k) := numeral_semiterm k k
  refine (Language.IsSemisentence.quote (V := M) assignmentLengthDef.val).subst
    (IsSemitermVec.doubleton.mpr ⟨hu,ht.isSemiterm⟩) ?_
  simp only [Nat.cast_ofNat]
  rw [termShiftVec_cons₂ hu.isUTerm ht.isSemiterm.isUTerm,numeral_shift,ht.termShift_eq]

theorem boundAssignmentLengthCode_fvar (k : M) :
    subst ℒₒᵣ (fvarVec k) (boundAssignmentLengthCode k) =
      subst ℒₒᵣ ?[numeral k,assignmentCode k] (⌜assignmentLengthDef.val⌝ : M) := by
  unfold boundAssignmentLengthCode
  have hw := isSemitermVec_fvarVec (L := ℒₒᵣ) k 0
  have hlen : IsSemiformula ℒₒᵣ (2:M) (⌜assignmentLengthDef.val⌝ : M) :=
    Sentence.quote_isSemiformula (V := M) assignmentLengthDef.val
  have ht := (boundAssignmentCode_closed k).isSemiterm
  have hu : IsSemiterm ℒₒᵣ k (numeral k) := numeral_semiterm k k
  have hv : IsSemitermVec ℒₒᵣ (2:M) k ?[numeral k,boundAssignmentCode k] :=
    IsSemitermVec.doubleton.mpr ⟨hu,ht⟩
  rw [substs_substs hlen hw hv,termSubstVec_cons₂ hu.isUTerm ht.isUTerm,
    numeral_substs hw,boundAssignment_fvar_roundtrip]

theorem provable_boundAssignmentLengthBlock (k : M) :
    Provable (𝗣𝗔 : ArithmeticTheory) (qqAlls (boundAssignmentLengthCode k) k) := by
  apply Provable.qqAlls_of_subst_fvarVec (boundAssignmentLengthCode_closed k)
  rw [boundAssignmentLengthCode_fvar]
  exact provable_nativeAssignmentLength k

noncomputable def packedWitnessTemplate : ArithmeticSemisentence 3 :=
  “u a k. u = a ∧ !assignmentLengthDef.val k u”

noncomputable def packedWitnessBody (k : M) : M :=
  subst ℒₒᵣ ?[^#0,termBShift ℒₒᵣ (boundAssignmentCode k),numeral k]
    (⌜packedWitnessTemplate⌝ : M)

noncomputable def packedWitnessCode (k : M) : M := ^∃ (packedWitnessBody k)

theorem packedWitnessBody_closed (k : M) : (ℒₒᵣ).IsSemisentence (k+1) (packedWitnessBody k) := by
  unfold packedWitnessBody
  have ht := boundAssignmentCode_closed k
  have hu : IsSemiterm ℒₒᵣ (k+1) (numeral k) := numeral_semiterm _ _
  have hz : IsSemiterm ℒₒᵣ (k+1) (^#(0:M)) := by simp
  have hs := ht.isSemiterm.termBShift
  have hV : IsSemitermVec ℒₒᵣ (3:M) (k+1)
      ?[^#0,termBShift ℒₒᵣ (boundAssignmentCode k),numeral k] := by
    have h := (IsSemitermVec.doubleton.mpr ⟨hs,hu⟩).adjoin hz
    simpa only [show (2:M)+1=3 by norm_num] using h
  apply (Language.IsSemisentence.quote (V := M) packedWitnessTemplate).subst hV
  simp only [Nat.cast_ofNat]
  rw [show (3:M)=2+1 by norm_num,termShiftVec_cons hz.isUTerm
    ((IsSemitermVec.doubleton.mpr ⟨hs,hu⟩).isUTerm),termShift_bvar,termShiftVec_cons₂ hs.isUTerm hu.isUTerm,
    numeral_shift,←termBShift_termShift ht.isSemiterm,ht.termShift_eq]

theorem packedWitnessCode_closed (k : M) : (ℒₒᵣ).IsSemisentence k (packedWitnessCode k) :=
  Language.IsSemisentence.exs_iff.mpr (packedWitnessBody_closed k)

noncomputable def packedWitnessFreeBody (k : M) : Bootstrapping.Semiformula M ℒₒᵣ 1 :=
  (⌜packedWitnessTemplate⌝ : Bootstrapping.Semiformula M ℒₒᵣ 3).subst
    ![Bootstrapping.Semiterm.bvar 0,(assignment k).bShift,𝕹 k]

theorem packedWitnessFreeBody_val (k : M) :
    (packedWitnessFreeBody k).val = subst ℒₒᵣ ?[^#0,termBShift ℒₒᵣ (assignmentCode k),numeral k]
      (⌜packedWitnessTemplate⌝ : M) := by
  simp [packedWitnessFreeBody,Sentence.quote_eq,Matrix.vecHead,Matrix.vecTail,
    Bootstrapping.Semiterm.bvar]

theorem packedWitnessCode_fvar (k : M) :
    subst ℒₒᵣ (fvarVec k) (packedWitnessCode k) = ^∃ (packedWitnessFreeBody k).val := by
  rw [packedWitnessCode,substs_ex (packedWitnessBody_closed k).isSemiformula.isUFormula,packedWitnessFreeBody_val,packedWitnessBody]
  have ht := (boundAssignmentCode_closed k).isSemiterm
  have hu : IsSemiterm ℒₒᵣ (k+1) (numeral k) := numeral_semiterm _ _
  have hz : IsSemiterm ℒₒᵣ (k+1) (^#(0:M)) := by simp
  have hs := ht.termBShift
  have hV : IsSemitermVec ℒₒᵣ (3:M) (k+1)
      ?[^#0,termBShift ℒₒᵣ (boundAssignmentCode k),numeral k] := by
    have h := (IsSemitermVec.doubleton.mpr ⟨hs,hu⟩).adjoin hz
    simpa only [show (2:M)+1=3 by norm_num] using h
  have hQ := (isSemitermVec_fvarVec (L := ℒₒᵣ) k (0:M)).qVec
  have hTemplate : IsSemiformula ℒₒᵣ (3:M) (⌜packedWitnessTemplate⌝ : M) :=
    Sentence.quote_isSemiformula (V := M) packedWitnessTemplate
  have hzero : (qVec ℒₒᵣ (fvarVec k)).[0] = ^#0 := by simp [qVec]
  rw [substs_substs hTemplate hQ hV]
  rw [show (3:M)=2+1 by norm_num,termSubstVec_cons hz.isUTerm
    ((IsSemitermVec.doubleton.mpr ⟨hs,hu⟩).isUTerm),termSubstVec_cons₂ hs.isUTerm hu.isUTerm,
      termSubst_bvar,hzero,substs_qVec_bShift ht (isSemitermVec_fvarVec k 0),
      boundAssignment_fvar_roundtrip,numeral_substs hQ]

theorem provable_packedWitnessBlock (k : M) :
    Provable (𝗣𝗔 : ArithmeticTheory) (qqAlls (packedWitnessCode k) k) := by
  apply Provable.qqAlls_of_subst_fvarVec (packedWitnessCode_closed k)
  rw [packedWitnessCode_fvar]
  have hr : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ Bootstrapping.Semiformula.equal (assignment k) (assignment k) :=
    tprovable_equal_refl _ _
  have hLen := tprovable_nativeAssignmentLength k
  have hConj := K_intro hr hLen
  have hw : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (packedWitnessFreeBody k).subst ![assignment k] := by
    simpa [packedWitnessFreeBody,packedWitnessTemplate,nativeAssignmentLength,typed_quote_rew_subst,
      Bootstrapping.Semiformula.substs_substs,Matrix.vecHead,Matrix.vecTail] using hConj
  exact tprovable_iff_provable.mp
    (TProof.subst_imp_exs (T := (𝗣𝗔 : ArithmeticTheory)) (packedWitnessFreeBody k) (assignment k) ⨀ hw)

end TruthLib.RigidityArithmeticUpper.SatBlock
