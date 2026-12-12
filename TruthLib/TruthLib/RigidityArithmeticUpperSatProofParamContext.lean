import TruthLib.RigidityArithmeticUpperSatProofParamEx

/-! Native quantified block covariance relative to a common ambient
arithmetic premise. In particular the premise may mention the raw
coded vector and its head/tail, but its free names do not become
eigenvariables of the other formulas' arbitrary internal block. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 500000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem native_qqAlls_imp_context {k p q : M}
    (hp : IsSemiformula ℒₒᵣ k p) (hq : IsSemiformula ℒₒᵣ k q) (C : Formula M ℒₒᵣ)
    (h : Provable (𝗣𝗔 : ArithmeticTheory)
      (imp ℒₒᵣ (shiftBy k C.val) (imp ℒₒᵣ (subst ℒₒᵣ (fvarVec k) (shiftBy k p))
        (subst ℒₒᵣ (fvarVec k) (shiftBy k q))))) :
    Provable (𝗣𝗔 : ArithmeticTheory) (imp ℒₒᵣ C.val (imp ℒₒᵣ (qqAlls p k) (qqAlls q k))) := by
  have hV : IsSemitermVec ℒₒᵣ k 0 (fvarVec k) := isSemitermVec_fvarVec k 0
  let P : Formula M ℒₒᵣ := ⟨_,(shiftBy_semiformula hp k).subst hV⟩
  let Q : Formula M ℒₒᵣ := ⟨_,(shiftBy_semiformula hq k).subst hV⟩
  let C' : Formula M ℒₒᵣ := ⟨_,shiftBy_semiformula C.isSemiformula k⟩
  have h0 : Derivable (𝗣𝗔 : ArithmeticTheory) (insert (C' 🡒 P 🡒 Q).val (∅:M)) :=
    by
      rw [Bootstrapping.Semiformula.val_imp,Bootstrapping.Semiformula.val_imp]
      exact h.toDerivable
  have h₁ := Derivable.insert_neg_of_imp (φ := C') (ψ := P 🡒 Q) h0
  have h₂ := Derivable.insert_neg_of_imp (φ := P) (ψ := Q) h₁.exchange
  have hD : Derivable (𝗣𝗔 : ArithmeticTheory) (insert (shiftBy k (neg ℒₒᵣ C.val))
      (insert (neg ℒₒᵣ (subst ℒₒᵣ (fvarVec k) (shiftBy k p)))
        ({subst ℒₒᵣ (fvarVec k) (shiftBy k q)} : M))) := by
    rw [shiftBy_neg C.isSemiformula]
    exact h₂.ofSetEq (by intro x; simp [C',P,Q]; tauto)
  have hh := derive_qqAlls_parametric_context (T := (𝗣𝗔 : ArithmeticTheory)) hq hp C.isSemiformula.neg hD
  have hInner : Derivable (𝗣𝗔 : ArithmeticTheory)
      (insert ((neg ℒₒᵣ (qqAlls p k)) ^⋎ (qqAlls q k)) ({neg ℒₒᵣ C.val}:M)) :=
    Derivable.or (s := ({neg ℒₒᵣ C.val}:M)) (hh.ofSetEq (by intro x; simp; tauto))
  apply Derivable.toProvable
  change Derivable (𝗣𝗔 : ArithmeticTheory)
    (insert ((neg ℒₒᵣ C.val) ^⋎ ((neg ℒₒᵣ (qqAlls p k)) ^⋎ (qqAlls q k))) (∅:M))
  apply Derivable.or
  exact hInner.ofSetEq (by intro x; simp; tauto)

theorem native_qqExss_imp_context {k p q : M}
    (hp : IsSemiformula ℒₒᵣ k p) (hq : IsSemiformula ℒₒᵣ k q) (C : Formula M ℒₒᵣ)
    (h : Provable (𝗣𝗔 : ArithmeticTheory)
      (imp ℒₒᵣ (shiftBy k C.val) (imp ℒₒᵣ (subst ℒₒᵣ (fvarVec k) (shiftBy k p))
        (subst ℒₒᵣ (fvarVec k) (shiftBy k q))))) :
    Provable (𝗣𝗔 : ArithmeticTheory) (imp ℒₒᵣ C.val (imp ℒₒᵣ (qqExss p k) (qqExss q k))) := by
  have hv : IsSemitermVec ℒₒᵣ k 0 (fvarVec k) := isSemitermVec_fvarVec k 0
  let P : Formula M ℒₒᵣ := ⟨_,(shiftBy_semiformula hp k).subst hv⟩
  let Q : Formula M ℒₒᵣ := ⟨_,(shiftBy_semiformula hq k).subst hv⟩
  let C' : Formula M ℒₒᵣ := ⟨_,shiftBy_semiformula C.isSemiformula k⟩
  have hf : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ C' 🡒 P 🡒 Q := tprovable_iff_provable.mpr h
  have hn : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ C' 🡒 ∼Q 🡒 ∼P := by
    generalize P = A at hf ⊢
    generalize Q = B at hf ⊢
    generalize C' = G at hf ⊢
    cl_prover [hf]
  have h₀ : Provable (𝗣𝗔 : ArithmeticTheory)
      (imp ℒₒᵣ (shiftBy k C.val) (imp ℒₒᵣ (subst ℒₒᵣ (fvarVec k) (shiftBy k (neg ℒₒᵣ q)))
        (subst ℒₒᵣ (fvarVec k) (shiftBy k (neg ℒₒᵣ p))))) := by
    rw [shiftBy_neg hq,shiftBy_neg hp,substs_neg (shiftBy_semiformula hq k) hv,
      substs_neg (shiftBy_semiformula hp k) hv]
    exact tprovable_iff_provable.mp hn
  have h₁ := native_qqAlls_imp_context hq.neg hp.neg C h₀
  rw [←native_neg_qqExss hp.isUFormula,←native_neg_qqExss hq.isUFormula] at h₁
  let A : Formula M ℒₒᵣ := ⟨_,IsSemiformula.qqExss (by simpa using hp)⟩
  let B : Formula M ℒₒᵣ := ⟨_,IsSemiformula.qqExss (by simpa using hq)⟩
  have h₂ : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ C 🡒 ∼B 🡒 ∼A := tprovable_iff_provable.mpr h₁
  have h₃ : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ C 🡒 A 🡒 B := by
    generalize A = X at h₂ ⊢
    generalize B = Y at h₂ ⊢
    generalize C = G at h₂ ⊢
    cl_prover [h₂]
  exact tprovable_iff_provable.mp h₃

end TruthLib.RigidityArithmeticUpper.SatBlock
