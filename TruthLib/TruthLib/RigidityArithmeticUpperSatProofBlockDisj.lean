import TruthLib.RigidityArithmeticUpperSatProofBlockBoolean

/-! Native disjunction scope move for a homogeneous block of arbitrary
internal length and an independent side with ambient free names. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 550000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem shiftBy_or {n p q : M} (hp : IsSemiformula ℒₒᵣ n p) (hq : IsSemiformula ℒₒᵣ n q) (k : M) :
    shiftBy k (p ^⋎ q) = shiftBy k p ^⋎ shiftBy k q := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih =>
    rw [shiftBy_succ,ih,shiftBy_succ,shiftBy_succ,
      shift_or (shiftBy_semiformula hp k).isUFormula (shiftBy_semiformula hq k).isUFormula]

theorem provable_vacuous_exs_open_intro {p : M} (hp : IsSemiformula ℒₒᵣ 0 p) (k : M) :
    Provable (𝗣𝗔 : ArithmeticTheory) (imp ℒₒᵣ p (qqExss p k)) := by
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
    have hI : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ P 🡒 Q := tprovable_iff_provable.mpr ih
    have hE := TProof.subst_imp_exs (T := (𝗣𝗔 : ArithmeticTheory)) Q' (Bootstrapping.Semiterm.fvar 0)
    have he : Q'.subst ![Bootstrapping.Semiterm.fvar 0] = Q := by
      apply Bootstrapping.Semiformula.ext
      change subst ℒₒᵣ ?[^&0] (qqExss p k) = qqExss p k
      exact subst_eq_self_of_le hQ (by simp : IsUTermVec ℒₒᵣ (1:M) ?[^&0])
        (by simp) (by simp)
    rw [he] at hE
    rw [qqExss_succ]
    exact tprovable_iff_provable.mp (C_trans hI hE)

theorem open_shiftBy_or {p q k : M} (hp : IsSemiformula ℒₒᵣ 0 p) (hq : IsSemiformula ℒₒᵣ k q) :
    subst ℒₒᵣ (fvarVec k) (shiftBy k (p ^⋎ q)) =
      shiftBy k p ^⋎ subst ℒₒᵣ (fvarVec k) (shiftBy k q) := by
  rw [shiftBy_or (hp.weaken (by simp)) hq,
    substs_or (shiftBy_semiformula hp k).isUFormula (shiftBy_semiformula hq k).isUFormula,
    open_shiftBy_vacuous hp]

theorem provable_disj_qqExss {k p q : M}
    (hp : IsSemiformula ℒₒᵣ 0 p) (hq : IsSemiformula ℒₒᵣ k q) :
    Provable (𝗣𝗔 : ArithmeticTheory) (iff ℒₒᵣ (p ^⋎ qqExss q k) (qqExss (p ^⋎ q) k)) := by
  have hk : IsSemiformula ℒₒᵣ k p := hp.weaken (by simp)
  have hK : IsSemiformula ℒₒᵣ k (p ^⋎ q) := by simp [hk,hq]
  let C : Formula M ℒₒᵣ := ⟨p,hp⟩
  let O : Formula M ℒₒᵣ := ⟨shiftBy k p,shiftBy_semiformula hp k⟩
  let U : Formula M ℒₒᵣ := ⟨_,(shiftBy_semiformula hq k).subst (isSemitermVec_fvarVec k 0)⟩
  let A : Formula M ℒₒᵣ := ⟨qqExss q k,IsSemiformula.qqExss (by simpa using hq)⟩
  let B : Formula M ℒₒᵣ := ⟨qqExss (p ^⋎ q) k,IsSemiformula.qqExss (by simpa using hK)⟩
  let E : Formula M ℒₒᵣ := ⟨qqExss p k,IsSemiformula.qqExss (by simpa using hk)⟩
  have hA : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ A 🡒 B := by
    apply tprovable_iff_provable.mpr
    apply native_qqExss_imp_parametric hq hK
    rw [open_shiftBy_or hp hq]
    have h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ U 🡒 (O ⋎ U) := by
      generalize O = X
      generalize U = Y
      cl_prover
    exact tprovable_iff_provable.mp h
  have hE : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ E 🡒 B := by
    apply tprovable_iff_provable.mpr
    apply native_qqExss_imp_parametric hk hK
    rw [open_shiftBy_or hp hq,open_shiftBy_vacuous hp]
    have h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ O 🡒 (O ⋎ U) := by
      generalize O = X
      generalize U = Y
      cl_prover
    exact tprovable_iff_provable.mp h
  have hC : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ C 🡒 E :=
    tprovable_iff_provable.mpr (provable_vacuous_exs_open_intro hp k)
  have hR : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ ∼C 🡒 B 🡒 A := by
    apply tprovable_iff_provable.mpr
    apply native_qqExss_imp_context hK hq (∼C)
    rw [open_shiftBy_or hp hq,Bootstrapping.Semiformula.val_neg,shiftBy_neg hp]
    have h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ ∼O 🡒 (O ⋎ U) 🡒 U := by
      generalize O = X
      generalize U = Y
      cl_prover
    exact tprovable_iff_provable.mp h
  have h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (C ⋎ A) 🡘 B := by
    generalize C = X at hC hR ⊢
    generalize A = Y at hA hR ⊢
    generalize B = Z at hA hR hE ⊢
    generalize E = W at hC hE
    cl_prover [hA,hR,hC,hE]
  exact tprovable_iff_provable.mp h

end TruthLib.RigidityArithmeticUpper.SatBlock
