import TruthLib.RigidityArithmeticUpperSatProofTupleSurj

/-! Reverse existential packing for the literal decoded assignment.
The operand Q is interpreted on the raw vector. No injectivity of
decode on unconstrained natural numbers is needed. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 500000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def rawTupleLenBound (k : M) : Bootstrapping.Semiformula M ℒₒᵣ 1 :=
  (⌜lenDef.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst
    ![𝕹 k,Bootstrapping.Semiterm.bvar 0]

theorem rawTupleLenBound_free (k : M) : (rawTupleLenBound k).free = rawTupleLen k 0 := by
  simp [rawTupleLenBound,rawTupleLen,Bootstrapping.Semiformula.free,
    Bootstrapping.Semiformula.shift_substs,Bootstrapping.Semiformula.substs_substs,
    typed_quote_shift,Matrix.vecHead,Matrix.vecTail]

noncomputable def packedRawExistential (k : M) (Q : Bootstrapping.Semiformula M ℒₒᵣ 1) :
    Formula M ℒₒᵣ := ∃¹ (rawTupleLenBound k ⋏ Q)

theorem provable_pack_raw_exists_reverse {k p : M}
    (hp : (ℒₒᵣ).IsSemisentence k p)
    (Q : Bootstrapping.Semiformula M ℒₒᵣ 1)
    (h : Provable (𝗣𝗔 : ArithmeticTheory)
      (imp ℒₒᵣ (shiftBy k Q.free.val)
        (imp ℒₒᵣ (subst ℒₒᵣ (fvarVec k) (shiftBy k (rawPackedMatrix k 0)))
          (subst ℒₒᵣ (fvarVec k) (shiftBy k p))))) :
    Provable (𝗣𝗔 : ArithmeticTheory) (imp ℒₒᵣ (packedRawExistential k Q).val (qqExss p k)) := by
  let R : Formula M ℒₒᵣ := ⟨qqExss p k,IsSemiformula.qqExss (by simpa using hp.isSemiformula)⟩
  have hR : R.shift = R := by
    apply Bootstrapping.Semiformula.ext
    change shift ℒₒᵣ (qqExss p k) = qqExss p k
    rw [shift_qqExss hp.isSemiformula.isUFormula,hp.shift_eq]
  have hF : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      Q.free 🡒 rawTupleBlock k 0 🡒 R := tprovable_iff_provable.mpr
      (native_qqExss_imp_context (rawPackedMatrix_scoped k 0) hp.isSemiformula Q.free h)
  have hL := tprovable_rawTuple_surj k 0
  have hG : (rawTupleLenBound k ⋏ Q).free = rawTupleLen k 0 ⋏ Q.free := by
    simpa [Bootstrapping.Semiformula.free] using
      congrArg (fun A => A ⋏ Q.free) (rawTupleLenBound_free k)
  have hm : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (rawTupleLenBound k ⋏ Q).free 🡒 R.shift := by
    rw [hG,hR]
    generalize rawTupleLen k 0 = A at hL ⊢
    generalize rawTupleBlock k 0 = B at hL hF
    generalize Q.free = C at hF ⊢
    generalize R = D at hF ⊢
    cl_prover [hL,hF]
  exact tprovable_iff_provable.mp (TProof.exs_imp_of_free hm)

end TruthLib.RigidityArithmeticUpper.SatBlock
