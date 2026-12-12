import TruthLib.RigidityArithmeticUpperSatProofPackedAssignment
import TruthLib.RigidityArithmeticUpperSatProofArbitraryBlock

/-! Actual forward proof transformation for the internally arbitrary
length packed existential block. The open input has already linked
the original matrix with the literal reader at the actual assignment
term; the conclusion quantifies over one coded vector. The reverse
unpacking implication is separate. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 1200000

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem qqExss_closed_of_closed {p : M} (hp : (ℒₒᵣ).IsSentence p) (k : M) :
    (ℒₒᵣ).IsSentence (qqExss p k) := by
  refine Language.IsSemisentence.of_shift_eq (IsSemiformula.qqExss ?_) ?_
  · rw [zero_add]
    exact hp.isSemiformula.weaken (by simp)
  · rw [shift_qqExss hp.isSemiformula.isUFormula,hp.shift_eq]

theorem provable_dummy_exs_imp {p : M} (hp : (ℒₒᵣ).IsSentence p) (k : M) :
    Provable (𝗣𝗔 : ArithmeticTheory) (imp ℒₒᵣ (qqExss p k) p) := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    rw [qqExss_zero]
    let P : Formula M ℒₒᵣ := ⟨p,hp.isSemiformula⟩
    have h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ P 🡒 P := C_id
    exact tprovable_iff_provable.mp h
  case succ k ih =>
    have hQ := qqExss_closed_of_closed hp k
    let P : Formula M ℒₒᵣ := ⟨p,hp.isSemiformula⟩
    let Q : Formula M ℒₒᵣ := ⟨_,hQ.isSemiformula⟩
    let Q' : Bootstrapping.Semiformula M ℒₒᵣ 1 := ⟨Q.val,hQ.isSemiformula.weaken (by simp)⟩
    have hI : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ Q 🡒 P := tprovable_iff_provable.mpr ih
    have he : Q'.free = Q := by
      apply Bootstrapping.Semiformula.ext
      change substs1 ℒₒᵣ (^&0) (shift ℒₒᵣ (qqExss p k)) = qqExss p k
      rw [hQ.shift_eq]
      exact subst_eq_self_of_le hQ.isSemiformula (by simp : IsUTermVec ℒₒᵣ (1:M) ?[^&0])
        (by simp) (by simp)
    have hP : P.shift = P := Bootstrapping.Semiformula.ext hp.shift_eq
    have hOpen : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ Q'.free 🡒 P.shift := by
      rw [he,hP]
      exact hI
    rw [qqExss_succ]
    exact tprovable_iff_provable.mp (TProof.exs_imp_of_free hOpen)

noncomputable def packedUnaryExistential (k : M) (Q : Bootstrapping.Semiformula M ℒₒᵣ 1) :
    Formula M ℒₒᵣ :=
  ∃¹ (((⌜assignmentLengthDef.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst
    ![𝕹 k,Bootstrapping.Semiterm.bvar 0]) ⋏ Q)

theorem packedUnaryExistential_closed (k : M) {Q : Bootstrapping.Semiformula M ℒₒᵣ 1}
    (hQ : (ℒₒᵣ).IsSemisentence 1 Q.val) : (ℒₒᵣ).IsSentence (packedUnaryExistential k Q).val := by
  have h : (ℒₒᵣ).IsSemisentence (1:M) ((⌜assignmentLengthDef.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst
    (![𝕹 k,Bootstrapping.Semiterm.bvar 0] : Bootstrapping.SemitermVec M ℒₒᵣ 2 1)).val := by
    have hv : IsSemitermVec ℒₒᵣ (2:M) 1 ?[numeral k,^#0] := by simp
    have hh := (Language.IsSemisentence.quote (V := M) assignmentLengthDef.val).subst hv (by
      simp only [Nat.cast_ofNat,termShiftVec_cons₂ (numeral_uterm k) (by simp : IsUTerm ℒₒᵣ (^#(0:M))),
        numeral_shift,termShift_bvar])
    simpa [Sentence.quote_eq,Matrix.vecHead,Matrix.vecTail,Bootstrapping.Semiterm.bvar] using hh
  have hh := Language.IsSemisentence.and_iff.mpr ⟨h,hQ⟩
  exact Language.IsSemisentence.exs_iff.mpr (by simpa only [zero_add,Bootstrapping.Semiformula.val_and] using hh)

theorem provable_pack_exists_forward {k p : M}
    (hp : (ℒₒᵣ).IsSemisentence k p)
    (Q : Bootstrapping.Semiformula M ℒₒᵣ 1)
    (hQ : (ℒₒᵣ).IsSemisentence 1 Q.val)
    (h : Provable (𝗣𝗔 : ArithmeticTheory)
      (imp ℒₒᵣ (subst ℒₒᵣ (fvarVec k) p) (Q.subst ![assignment k]).val)) :
    Provable (𝗣𝗔 : ArithmeticTheory) (imp ℒₒᵣ (qqExss p k) (packedUnaryExistential k Q).val) := by
  let R := packedUnaryExistential k Q
  have hr := packedUnaryExistential_closed k hQ
  let G : Bootstrapping.Semiformula M ℒₒᵣ 1 :=
    ((⌜assignmentLengthDef.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst
    ![𝕹 k,Bootstrapping.Semiterm.bvar 0]) ⋏ Q
  have hE := TProof.subst_imp_exs (T := (𝗣𝗔 : ArithmeticTheory)) G (assignment k)
  have hE' : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      (nativeAssignmentLength k ⋏ Q.subst ![assignment k]) 🡒 R := by
    simpa [G,R,nativeAssignmentLength,packedUnaryExistential,Bootstrapping.Semiformula.substs_substs,
      Matrix.vecHead,Matrix.vecTail,Bootstrapping.Arithmetic.subst_numeral] using hE
  let P : Formula M ℒₒᵣ := ⟨_,hp.isSemiformula.subst (isSemitermVec_fvarVec k 0)⟩
  have hP : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ P 🡒 Q.subst ![assignment k] :=
    tprovable_iff_provable.mpr h
  have hL := tprovable_nativeAssignmentLength k
  have hR : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ P 🡒 R := by
    generalize nativeAssignmentLength k = A at hL hE'
    generalize Q.subst ![assignment k] = B at hP hE'
    generalize R = C at hE' ⊢
    generalize P = D at hP ⊢
    cl_prover [hL,hP,hE']
  have hsub : subst ℒₒᵣ (fvarVec k) R.val = R.val :=
    subst_eq_self_of_le hr.isSemiformula (isSemitermVec_fvarVec k 0).isUTerm (by simp) (by simp)
  have hR' : Provable (𝗣𝗔 : ArithmeticTheory)
      (imp ℒₒᵣ (subst ℒₒᵣ (fvarVec k) p) (subst ℒₒᵣ (fvarVec k) R.val)) := by
    rw [hsub]
    exact tprovable_iff_provable.mp hR
  have hRk : (ℒₒᵣ).IsSemisentence k R.val :=
    .of_shift_eq (hr.isSemiformula.weaken (by simp)) hr.shift_eq
  have hEx := native_qqExss_imp_of_free hp hRk hR'
  have hDummy := provable_dummy_exs_imp hr k
  let A : Formula M ℒₒᵣ := ⟨_,IsSemiformula.qqExss (by simpa using hp.isSemiformula)⟩
  let B : Formula M ℒₒᵣ := ⟨_,(qqExss_closed_of_closed hr k).isSemiformula⟩
  have tt : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ A 🡒 B := tprovable_iff_provable.mpr hEx
  have uu : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ B 🡒 R := tprovable_iff_provable.mpr hDummy
  exact tprovable_iff_provable.mp (C_trans tt uu)

end TruthLib.RigidityArithmeticUpper.SatBlock
