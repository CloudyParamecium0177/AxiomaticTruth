import TruthLib.RigidityArithmeticUpperSatProofParamContext

/-! Native object proof for peeling a Boolean connective across a
homogeneous block of fully arbitrary internal length. The common
side may contain ambient free names; it is merely independent of
the block's bound variables, and all capture is checked. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 750000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem shiftBy_and {n p q : M} (hp : IsSemiformula ℒₒᵣ n p) (hq : IsSemiformula ℒₒᵣ n q) (k : M) :
    shiftBy k (p ^⋏ q) = shiftBy k p ^⋏ shiftBy k q := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih =>
    rw [shiftBy_succ,ih,shiftBy_succ,shiftBy_succ,
      shift_and (shiftBy_semiformula hp k).isUFormula (shiftBy_semiformula hq k).isUFormula]

theorem provable_vacuous_exs_open_imp {p : M} (hp : IsSemiformula ℒₒᵣ 0 p) (k : M) :
    Provable (𝗣𝗔 : ArithmeticTheory) (imp ℒₒᵣ (qqExss p k) p) := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    rw [qqExss_zero]
    let P : Formula M ℒₒᵣ := ⟨p,hp⟩
    have h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ P 🡒 P := C_id
    exact tprovable_iff_provable.mp h
  case succ k ih =>
    have hQ : IsSemiformula ℒₒᵣ 0 (qqExss p k) := IsSemiformula.qqExss (by
      simp only [zero_add]
      exact hp.weaken (by simp))
    let P : Formula M ℒₒᵣ := ⟨p,hp⟩
    let Q : Formula M ℒₒᵣ := ⟨_,hQ⟩
    let Q' : Bootstrapping.Semiformula M ℒₒᵣ 1 := ⟨Q.val,hQ.weaken (by simp)⟩
    have hI : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ Q 🡒 P := tprovable_iff_provable.mpr ih
    have he : Q'.free = Q.shift := by
      apply Bootstrapping.Semiformula.ext
      change substs1 ℒₒᵣ (^&0) (shift ℒₒᵣ (qqExss p k)) = shift ℒₒᵣ (qqExss p k)
      exact subst_eq_self_of_le hQ.shift (by simp : IsUTermVec ℒₒᵣ (1:M) ?[^&0])
        (by simp) (by simp)
    have hOpen : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ Q'.free 🡒 P.shift := by
      rw [he]
      simpa using TProof.shift! hI
    rw [qqExss_succ]
    exact tprovable_iff_provable.mp (TProof.exs_imp_of_free hOpen)

theorem open_shiftBy_vacuous {p k : M} (hp : IsSemiformula ℒₒᵣ 0 p) :
    subst ℒₒᵣ (fvarVec k) (shiftBy k p) = shiftBy k p :=
  subst_eq_self_of_le (shiftBy_semiformula hp k) (isSemitermVec_fvarVec k 0).isUTerm
    (by simp) (by simp)

theorem open_shiftBy_and {p q k : M} (hp : IsSemiformula ℒₒᵣ 0 p) (hq : IsSemiformula ℒₒᵣ k q) :
    subst ℒₒᵣ (fvarVec k) (shiftBy k (p ^⋏ q)) =
      shiftBy k p ^⋏ subst ℒₒᵣ (fvarVec k) (shiftBy k q) := by
  rw [shiftBy_and (hp.weaken (by simp)) hq,
    substs_and (shiftBy_semiformula hp k).isUFormula (shiftBy_semiformula hq k).isUFormula,
    open_shiftBy_vacuous hp]

theorem provable_conj_qqExss {k p q : M}
    (hp : IsSemiformula ℒₒᵣ 0 p) (hq : IsSemiformula ℒₒᵣ k q) :
    Provable (𝗣𝗔 : ArithmeticTheory) (iff ℒₒᵣ (p ^⋏ qqExss q k) (qqExss (p ^⋏ q) k)) := by
  have hk : IsSemiformula ℒₒᵣ k p := hp.weaken (by simp)
  have hK : IsSemiformula ℒₒᵣ k (p ^⋏ q) := by simp [hk,hq]
  let C : Formula M ℒₒᵣ := ⟨p,hp⟩
  let O : Formula M ℒₒᵣ := ⟨shiftBy k p,shiftBy_semiformula hp k⟩
  let U : Formula M ℒₒᵣ := ⟨_,(shiftBy_semiformula hq k).subst (isSemitermVec_fvarVec k 0)⟩
  let A : Formula M ℒₒᵣ := ⟨qqExss q k,IsSemiformula.qqExss (by simpa using hq)⟩
  let B : Formula M ℒₒᵣ := ⟨qqExss (p ^⋏ q) k,IsSemiformula.qqExss (by simpa using hK)⟩
  have hF : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ C 🡒 A 🡒 B := by
    apply tprovable_iff_provable.mpr
    apply native_qqExss_imp_context hq hK C
    rw [open_shiftBy_and hp hq]
    have h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ O 🡒 U 🡒 (O ⋏ U) := by
      generalize O = X
      generalize U = Y
      cl_prover
    exact tprovable_iff_provable.mp h
  have hR : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ B 🡒 A := by
    apply tprovable_iff_provable.mpr
    apply native_qqExss_imp_parametric hK hq
    rw [open_shiftBy_and hp hq]
    have h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (O ⋏ U) 🡒 U := by
      generalize O = X
      generalize U = Y
      cl_prover
    exact tprovable_iff_provable.mp h
  have hC0 : Provable (𝗣𝗔 : ArithmeticTheory) (imp ℒₒᵣ (qqExss (p ^⋏ q) k) (qqExss p k)) := by
    apply native_qqExss_imp_parametric hK hk
    rw [open_shiftBy_and hp hq,open_shiftBy_vacuous hp]
    have h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (O ⋏ U) 🡒 O := by
      generalize O = X
      generalize U = Y
      cl_prover
    exact tprovable_iff_provable.mp h
  let E : Formula M ℒₒᵣ := ⟨qqExss p k,IsSemiformula.qqExss (by simpa using hk)⟩
  have hC1 : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ B 🡒 E := tprovable_iff_provable.mpr hC0
  have hC2 : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ E 🡒 C :=
    tprovable_iff_provable.mpr (provable_vacuous_exs_open_imp hp k)
  have h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (C ⋏ A) 🡘 B := by
    generalize C = X at hF hC2 ⊢
    generalize A = Y at hF hR ⊢
    generalize B = Z at hF hR hC1 ⊢
    generalize E = W at hC1 hC2
    cl_prover [hF,hR,hC1,hC2]
  exact tprovable_iff_provable.mp h

end TruthLib.RigidityArithmeticUpper.SatBlock
