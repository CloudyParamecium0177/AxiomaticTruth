import TruthLib.RigidityArithmeticUpperSatProofDeterministicBlock
import AlphaCentauri.Bootstrapping.Proof.UniversalClosure

/-! Internally arbitrary quantifier block inference, at actual native
proof codes. The length k belongs to the source model, not Lean ℕ.
Free names occur only in the intermediate arithmetized derivation;
the final block bodies are genuinely free-name closed. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
set_option maxHeartbeats 900000
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem native_neg_qqExss {p : M} (hp : IsUFormula ℒₒᵣ p) (k : M) :
    neg ℒₒᵣ (qqExss p k) = qqAlls (neg ℒₒᵣ p) k := by
  have h := neg_qqAlls hp.neg k
  rw [hp.neg_neg] at h
  rw [←h]
  exact (isUFormula_qqAlls.mpr hp.neg).neg_neg

theorem native_qqAlls_imp_of_free {k p q : M}
    (hp : (ℒₒᵣ).IsSemisentence k p) (hq : (ℒₒᵣ).IsSemisentence k q)
    (h : Provable (𝗣𝗔 : ArithmeticTheory)
      (imp ℒₒᵣ (subst ℒₒᵣ (fvarVec k) p) (subst ℒₒᵣ (fvarVec k) q))) :
    Provable (𝗣𝗔 : ArithmeticTheory) (imp ℒₒᵣ (qqAlls p k) (qqAlls q k)) := by
  have hV : IsSemitermVec ℒₒᵣ k 0 (fvarVec k) := isSemitermVec_fvarVec k 0
  let P : Formula M ℒₒᵣ := ⟨_,hp.isSemiformula.subst hV⟩
  let Q : Formula M ℒₒᵣ := ⟨_,hq.isSemiformula.subst hV⟩
  have h0 : Derivable (𝗣𝗔 : ArithmeticTheory) (insert (P 🡒 Q).val (∅:M)) := by
    change Derivable (𝗣𝗔 : ArithmeticTheory)
      (insert (imp ℒₒᵣ (subst ℒₒᵣ (fvarVec k) p) (subst ℒₒᵣ (fvarVec k) q)) (∅:M))
    simpa only [insert_empty_eq] using h.toDerivable
  have hD : Derivable (𝗣𝗔 : ArithmeticTheory)
      (insert (neg ℒₒᵣ (subst ℒₒᵣ (fvarVec k) p)) ({subst ℒₒᵣ (fvarVec k) q} : M)) := by
    have hh := Derivable.insert_neg_of_imp (T := (𝗣𝗔 : ArithmeticTheory)) (φ := P) (ψ := Q) (s := (∅:M)) h0
    simpa only [P,Q,Bootstrapping.Semiformula.val_neg,insert_empty_eq] using hh
  have hh := Derivable.neg_qqAlls_qqAlls (T := (𝗣𝗔 : ArithmeticTheory)) hq hp hD
  apply Derivable.toProvable
  exact Derivable.or (s := (∅:M)) (p := neg ℒₒᵣ (qqAlls p k)) (q := qqAlls q k)
    (hh.ofSetEq (by intro x; simp [or_comm]))

theorem native_qqExss_imp_of_free {k p q : M}
    (hp : (ℒₒᵣ).IsSemisentence k p) (hq : (ℒₒᵣ).IsSemisentence k q)
    (h : Provable (𝗣𝗔 : ArithmeticTheory)
      (imp ℒₒᵣ (subst ℒₒᵣ (fvarVec k) p) (subst ℒₒᵣ (fvarVec k) q))) :
    Provable (𝗣𝗔 : ArithmeticTheory) (imp ℒₒᵣ (qqExss p k) (qqExss q k)) := by
  have hv : IsSemitermVec ℒₒᵣ k 0 (fvarVec k) := isSemitermVec_fvarVec k 0
  let P : Formula M ℒₒᵣ := ⟨_,hp.isSemiformula.subst hv⟩
  let Q : Formula M ℒₒᵣ := ⟨_,hq.isSemiformula.subst hv⟩
  have hf : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ P 🡒 Q := tprovable_iff_provable.mpr h
  have hn : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ ∼Q 🡒 ∼P := by
    generalize P = A at hf ⊢
    generalize Q = B at hf ⊢
    cl_prover [hf]
  have h₀ : Provable (𝗣𝗔 : ArithmeticTheory)
      (imp ℒₒᵣ (subst ℒₒᵣ (fvarVec k) (neg ℒₒᵣ q)) (subst ℒₒᵣ (fvarVec k) (neg ℒₒᵣ p))) := by
    rw [substs_neg hq.isSemiformula hv,substs_neg hp.isSemiformula hv]
    exact tprovable_iff_provable.mp hn
  have h₁ := native_qqAlls_imp_of_free (Language.IsSemisentence.neg_iff.mpr hq)
    (Language.IsSemisentence.neg_iff.mpr hp) h₀
  rw [←native_neg_qqExss hp.isSemiformula.isUFormula,
    ←native_neg_qqExss hq.isSemiformula.isUFormula] at h₁
  let A : Formula M ℒₒᵣ := ⟨_,IsSemiformula.qqExss (by simpa using hp.isSemiformula)⟩
  let B : Formula M ℒₒᵣ := ⟨_,IsSemiformula.qqExss (by simpa using hq.isSemiformula)⟩
  have h₂ : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ ∼B 🡒 ∼A := tprovable_iff_provable.mpr h₁
  have h₃ : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ A 🡒 B := by
    generalize A = X at h₂ ⊢
    generalize B = Y at h₂ ⊢
    cl_prover [h₂]
  exact tprovable_iff_provable.mp h₃

end TruthLib.RigidityArithmeticUpper.SatBlock
