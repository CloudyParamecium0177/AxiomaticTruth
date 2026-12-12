import TruthLib.RigidityArithmeticUpperRelativeSingleGuard
import TruthLib.RigidityArithmeticUpperSatInductionReindex
import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.QuantifierBlock
namespace TruthLib.RigidityArithmeticUpper
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {T : ArithmeticTheory} [T.Δ₁] [𝗜𝚺₁ ⪯ T]

noncomputable def supportGuard (P : Semiformula M ℒₒᵣ 1) (f : M) :
    Semiformula M ℒₒᵣ 0 :=
  ∀¹ (((⌜bitDef.val⌝ : Semiformula M ℒₒᵣ 2).subst
    ![Semiterm.bvar 0, ⟨numeral f, by simp⟩]) 🡒 P)

theorem supportGuard_closed (P : Semiformula M ℒₒᵣ 1)
    (hP : (ℒₒᵣ).IsSemisentence (1:M) P.val) (f : M) :
    (ℒₒᵣ).IsSentence (supportGuard P f).val := by
  let B : Semiformula M ℒₒᵣ 2 := ⌜bitDef.val⌝
  let w : Bootstrapping.SemitermVec M ℒₒᵣ 2 1 := ![Semiterm.bvar 0, 𝕹 f]
  have hC : (ℒₒᵣ).IsSemisentence (1:M) (B.subst w).val := by
    simpa only [Nat.cast_one] using SatBlock.subst_no_free_names B
      (Language.IsSemisentence.quote (V := M) bitDef.val) w (by
        intro i
        cases i using Fin.cases with
        | zero => simp [w]
        | succ j =>
          have hj : j = 0 := Subsingleton.elim _ _
          subst j
          apply Semiterm.ext
          simp [w,Semiterm.shift,numeral_shift])
  change (ℒₒᵣ).IsSemisentence (0:M) (^∀ (imp ℒₒᵣ (B.subst w).val P.val))
  apply Language.IsSemisentence.all_iff.mpr
  simpa only [zero_add] using (Language.IsSemisentence.imp_iff.mpr ⟨hC,hP⟩)

private def bitSigmaOne : 𝚺ᴬ₁.Semisentence 2 := .mkSigma bitDef.val (by
  have h := bitDef.sigma_prop
  exact h.mono (by decide))

set_option maxHeartbeats 1500000 in
theorem native_supportGuard_project (P : Semiformula M ℒₒᵣ 1) {f p : M}
    (hp : p ∈ f) :
    T.internalize M ⊢ supportGuard P f 🡒 P.subst ![𝕹 p] := by
  let B : Semiformula M ℒₒᵣ 2 := ⌜bitDef.val⌝
  let C : Semiformula M ℒₒᵣ 1 :=
    B.subst ![Semiterm.bvar 0, ⟨numeral f, by simp⟩]
  have hM : T.internalize M ⊢ B.subst ![𝕹 p, 𝕹 f] := by
    have h := tprovable_subst_numeral_of_sigma1 (T := T) bitSigmaOne (w := ![p,f])
      (by
        simp [bitSigmaOne, bitDef]
        exact ⟨exp_le_of_mem hp, hp⟩)
    have e : (fun i : Fin 2 => (𝕹 (![p,f] i) : Term M ℒₒᵣ)) = ![𝕹 p,𝕹 f] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => have hj : j = 0 := Subsingleton.elim _ _; subst j; rfl
    rw [e] at h
    simpa [B,bitSigmaOne] using h
  have e : C.subst (m := 0) ![𝕹 p] = B.subst ![𝕹 p,𝕹 f] := by
    rw [show C = B.subst ![Semiterm.bvar 0, ⟨numeral f, by simp⟩] by rfl,
      Semiformula.substs_substs]
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      apply Semiterm.ext
      change termSubst ℒₒᵣ (numeral p ∷ 0) (numeral f) = numeral f
      exact numeral_substs (n := 1) (m := 0) (by simp) f
  have hs : T.internalize M ⊢ (∀¹ (C 🡒 P)) 🡒 (C 🡒 P).subst ![𝕹 p] := by
    have hh : [∀¹ (C 🡒 P)] ⊢[T.internalize M] ∀¹ (C 🡒 P) := Entailment.FiniteContext.id
    exact Entailment.FiniteContext.deduct' (TProof.specialize_with_ctx! hh (𝕹 p))
  rw [Semiformula.substs_imp,e] at hs
  change T.internalize M ⊢ (∀¹ (C 🡒 P)) 🡒 P.subst ![𝕹 p]
  generalize (∀¹ (C 🡒 P)) = X at *
  generalize B.subst (m := 0) ![𝕹 p,𝕹 f] = Y at *
  generalize P.subst (m := 0) ![𝕹 p] = Z at *
  cl_prover [hs,hM]
end TruthLib.RigidityArithmeticUpper

namespace TruthLib.RigidityArithmeticUpper
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {T : ArithmeticTheory} [T.Δ₁] [𝗜𝚺₁ ⪯ T]

set_option maxHeartbeats 1800000 in
/-- Compress exact relative arithmetic proof with arbitrary internally
finite support to a single quantified guard. Only one-way internal
certificates are needed, and they are consumed per actual extra leaf. -/
theorem native_supportGuard_compact (P : Semiformula M ℒₒᵣ 1) {f q : M}
    (hP : (ℒₒᵣ).IsSemisentence (1:M) P.val)
    (hSent : ∀ p ∈ f, (ℒₒᵣ).IsSentence p)
    (hCert : ∀ p (hp : p ∈ f), T.internalize M ⊢
      P.subst ![𝕹 p] 🡒 (⟨p,(hSent p hp).1⟩ : Semiformula M ℒₒᵣ 0))
    (hq : RelativeProvable T (· ∈ f) q) :
    Provable T (imp ℒₒᵣ (supportGuard P f).val q) := by
  apply relative_deduction_single_guard T (supportGuard_closed P hP f) hSent _ hq
  intro p hp
  have h₁ := native_supportGuard_project (T := T) P hp
  have h₂ := hCert p hp
  let Q : Semiformula M ℒₒᵣ 0 := ⟨p,(hSent p hp).1⟩
  have h₃ : T.internalize M ⊢ supportGuard P f 🡒 Q := by
    change T.internalize M ⊢ P.subst ![𝕹 p] 🡒 Q at h₂
    generalize supportGuard P f = A at h₁ ⊢
    generalize P.subst (m := 0) ![𝕹 p] = B at h₁ h₂
    exact Entailment.C_trans h₁ h₂
  exact tprovable_iff_provable.mp h₃

end TruthLib.RigidityArithmeticUpper
