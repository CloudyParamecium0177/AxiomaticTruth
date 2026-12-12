import TruthLib.RigidityArithmeticUpperSatProofParamBlock
import TruthLib.RigidityArithmeticUpperSatProofArbitraryBlock

/-! Literal native block covariance with ambient parameters.
The opening premise shifts every ambient free name by the full internal
block length. The final controlled closing step restores every such
ambient name unchanged. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 500000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem shiftBy_neg {n p : M} (hp : IsSemiformula ℒₒᵣ n p) (k : M) :
    shiftBy k (neg ℒₒᵣ p) = neg ℒₒᵣ (shiftBy k p) := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih => rw [shiftBy_succ,shiftBy_succ,ih,shift_neg (shiftBy_semiformula hp k)]

theorem native_qqAlls_imp_parametric {k p q : M}
    (hp : IsSemiformula ℒₒᵣ k p) (hq : IsSemiformula ℒₒᵣ k q)
    (h : Provable (𝗣𝗔 : ArithmeticTheory)
      (imp ℒₒᵣ (subst ℒₒᵣ (fvarVec k) (shiftBy k p))
        (subst ℒₒᵣ (fvarVec k) (shiftBy k q)))) :
    Provable (𝗣𝗔 : ArithmeticTheory) (imp ℒₒᵣ (qqAlls p k) (qqAlls q k)) := by
  have hV : IsSemitermVec ℒₒᵣ k 0 (fvarVec k) := isSemitermVec_fvarVec k 0
  let P : Formula M ℒₒᵣ := ⟨_,(shiftBy_semiformula hp k).subst hV⟩
  let Q : Formula M ℒₒᵣ := ⟨_,(shiftBy_semiformula hq k).subst hV⟩
  have h0 : Derivable (𝗣𝗔 : ArithmeticTheory) (insert (P 🡒 Q).val (∅:M)) := by
    change Derivable (𝗣𝗔 : ArithmeticTheory)
      (insert (imp ℒₒᵣ (subst ℒₒᵣ (fvarVec k) (shiftBy k p))
        (subst ℒₒᵣ (fvarVec k) (shiftBy k q))) (∅:M))
    simpa only [insert_empty_eq] using h.toDerivable
  have hD : Derivable (𝗣𝗔 : ArithmeticTheory)
      (insert (neg ℒₒᵣ (subst ℒₒᵣ (fvarVec k) (shiftBy k p)))
        ({subst ℒₒᵣ (fvarVec k) (shiftBy k q)} : M)) := by
    have hh := Derivable.insert_neg_of_imp (T := (𝗣𝗔 : ArithmeticTheory)) (φ := P) (ψ := Q) (s := (∅:M)) h0
    simpa only [P,Q,Bootstrapping.Semiformula.val_neg,insert_empty_eq] using hh
  have hh := derive_qqAlls_parametric (T := (𝗣𝗔 : ArithmeticTheory)) hq hp hD
  apply Derivable.toProvable
  exact Derivable.or (s := (∅:M)) (p := neg ℒₒᵣ (qqAlls p k)) (q := qqAlls q k)
    (hh.ofSetEq (by intro x; simp [or_comm]))

theorem native_qqExss_imp_parametric {k p q : M}
    (hp : IsSemiformula ℒₒᵣ k p) (hq : IsSemiformula ℒₒᵣ k q)
    (h : Provable (𝗣𝗔 : ArithmeticTheory)
      (imp ℒₒᵣ (subst ℒₒᵣ (fvarVec k) (shiftBy k p))
        (subst ℒₒᵣ (fvarVec k) (shiftBy k q)))) :
    Provable (𝗣𝗔 : ArithmeticTheory) (imp ℒₒᵣ (qqExss p k) (qqExss q k)) := by
  have hv : IsSemitermVec ℒₒᵣ k 0 (fvarVec k) := isSemitermVec_fvarVec k 0
  let P : Formula M ℒₒᵣ := ⟨_,(shiftBy_semiformula hp k).subst hv⟩
  let Q : Formula M ℒₒᵣ := ⟨_,(shiftBy_semiformula hq k).subst hv⟩
  have hf : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ P 🡒 Q := tprovable_iff_provable.mpr h
  have hn : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ ∼Q 🡒 ∼P := by
    generalize P = A at hf ⊢
    generalize Q = B at hf ⊢
    cl_prover [hf]
  have h₀ : Provable (𝗣𝗔 : ArithmeticTheory)
      (imp ℒₒᵣ (subst ℒₒᵣ (fvarVec k) (shiftBy k (neg ℒₒᵣ q)))
        (subst ℒₒᵣ (fvarVec k) (shiftBy k (neg ℒₒᵣ p)))) := by
    rw [shiftBy_neg hq,shiftBy_neg hp,substs_neg (shiftBy_semiformula hq k) hv,
      substs_neg (shiftBy_semiformula hp k) hv]
    exact tprovable_iff_provable.mp hn
  have h₁ := native_qqAlls_imp_parametric hq.neg hp.neg h₀
  rw [←native_neg_qqExss hp.isUFormula,←native_neg_qqExss hq.isUFormula] at h₁
  let A : Formula M ℒₒᵣ := ⟨_,IsSemiformula.qqExss (by simpa using hp)⟩
  let B : Formula M ℒₒᵣ := ⟨_,IsSemiformula.qqExss (by simpa using hq)⟩
  have h₂ : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ ∼B 🡒 ∼A := tprovable_iff_provable.mpr h₁
  have h₃ : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ A 🡒 B := by
    generalize A = X at h₂ ⊢
    generalize B = Y at h₂ ⊢
    cl_prover [h₂]
  exact tprovable_iff_provable.mp h₃

end TruthLib.RigidityArithmeticUpper.SatBlock
