import TruthLib.RigidityArithmeticUpperSatProofBase
import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.QuantifierBlock

/-! Proof-producing elimination of an exactly identified index.
Unlike an external evaluation lemma this accepts arbitrary native
source formula codes and supplies an actual derivation in PA.
It is the first rule needed to strip the numeral/tuple witnesses in
the literal reader without standardness assumptions on that reader. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def pointGuard (t : Term M ℒₒᵣ) : Bootstrapping.Semiformula M ℒₒᵣ 1 :=
  (Bootstrapping.Semiterm.bvar 0 ≐ t.bShift)

theorem pointGuard_subst (u t : Term M ℒₒᵣ) : (pointGuard t).subst ![u] = (u ≐ t) := by
  simp [pointGuard]

theorem pointGuard_free (t : Term M ℒₒᵣ) :
    (pointGuard t).free = (Bootstrapping.Semiterm.fvar 0 ≐ t.shift) := by
  simp [pointGuard,Bootstrapping.Semiformula.free,←Bootstrapping.Semiterm.bShift_shift_comm]

theorem tprovable_all_point_guard (P : Bootstrapping.Semiformula M ℒₒᵣ 1) (t : Term M ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      (∀¹ (pointGuard t 🡒 P)) 🡘 P.subst ![t] := by
  have a := TProof.all_imp_subst (T := (𝗣𝗔 : ArithmeticTheory)) (pointGuard t 🡒 P) t
  have r : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (t ≐ t) := tprovable_equal_refl (𝗣𝗔 : ArithmeticTheory) t
  rw [Bootstrapping.Semiformula.substs_imp,pointGuard_subst] at a
  have fwd : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (∀¹ (pointGuard t 🡒 P)) 🡒 P.subst ![t] := by
    generalize (∀¹ (pointGuard t 🡒 P)) = X at a ⊢
    generalize P.subst ![t] = Y at a ⊢
    generalize (t ≐ t) = Z at a r
    cl_prover [a,r]
  have rev : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ P.subst ![t] 🡒 ∀¹ (pointGuard t 🡒 P) := by
    apply TProof.generalize_imp
    rw [Bootstrapping.Semiformula.free_imp,pointGuard_free,Bootstrapping.Semiformula.free,
      Bootstrapping.Semiformula.shift_substs]
    let z : Term M ℒₒᵣ := Bootstrapping.Semiterm.fvar 0
    have e : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (z ≐ t.shift) 🡒 (t.shift ≐ z) :=
      tprovable_equal_symm_imp (𝗣𝗔 : ArithmeticTheory) z t.shift
    have h := Bootstrapping.Arithmetic.replace (𝗣𝗔 : ArithmeticTheory) P.shift t.shift z
    change (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      P.shift.subst ![t.shift] 🡒 ((z ≐ t.shift) 🡒 P.shift.subst ![z])
    generalize P.shift.subst ![t.shift] = X at h ⊢
    generalize P.shift.subst ![z] = Y at h ⊢
    generalize (t.shift ≐ z) = E at h e
    generalize (z ≐ t.shift) = G at e ⊢
    cl_prover [e,h]
  generalize (∀¹ (pointGuard t 🡒 P)) = X at fwd rev ⊢
  generalize P.subst ![t] = Y at fwd rev ⊢
  cl_prover [fwd,rev]

theorem tprovable_exs_point_guard (P : Bootstrapping.Semiformula M ℒₒᵣ 1) (t : Term M ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      (∃¹ (pointGuard t ⋏ P)) 🡘 P.subst ![t] := by
  have h := tprovable_all_point_guard (∼P) t
  have he : (∼(∀¹ (pointGuard t 🡒 (∼P)))) = ∃¹ (pointGuard t ⋏ P) := by
    simp [Bootstrapping.Semiformula.imp_def]
  rw [Bootstrapping.Semiformula.substs_neg] at h
  rw [←he]
  generalize (∀¹ (pointGuard t 🡒 (∼P))) = X at h ⊢
  generalize P.subst ![t] = Y at h ⊢
  cl_prover [h]

theorem tprovable_all_unique_guard (G P : Bootstrapping.Semiformula M ℒₒᵣ 1) (t : Term M ℒₒᵣ)
    (h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ ∀¹ (G 🡘 pointGuard t)) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (∀¹ (G 🡒 P)) 🡘 P.subst ![t] := by
  have hi : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (∀¹ (G 🡘 pointGuard t)) 🡒
      ∀¹ ((G 🡒 P) 🡘 (pointGuard t 🡒 P)) := by
    have hFree : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (G 🡘 pointGuard t).free 🡒
        ((G 🡒 P) 🡘 (pointGuard t 🡒 P)).free := by
      rw [Bootstrapping.Semiformula.free_iff,Bootstrapping.Semiformula.free_iff,
        Bootstrapping.Semiformula.free_imp,Bootstrapping.Semiformula.free_imp]
      cl_prover
    exact TProof.all_imp_all_of_free hFree
  have h₁ := hi ⨀ h
  have h₂ := tprovable_all_iff_all (T := (𝗣𝗔 : ArithmeticTheory)) (G 🡒 P) (pointGuard t 🡒 P) ⨀ h₁
  have h₃ := tprovable_all_point_guard P t
  generalize (∀¹ (G 🡒 P)) = X at h₂ ⊢
  generalize (∀¹ (pointGuard t 🡒 P)) = Y at h₂ h₃
  generalize P.subst ![t] = Z at h₃ ⊢
  cl_prover [h₂,h₃]

theorem tprovable_exs_unique_guard (G P : Bootstrapping.Semiformula M ℒₒᵣ 1) (t : Term M ℒₒᵣ)
    (h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ ∀¹ (G 🡘 pointGuard t)) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (∃¹ (G ⋏ P)) 🡘 P.subst ![t] := by
  have hi : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (∀¹ (G 🡘 pointGuard t)) 🡒
      ∀¹ ((G ⋏ P) 🡘 (pointGuard t ⋏ P)) := by
    have hFree : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (G 🡘 pointGuard t).free 🡒
        ((G ⋏ P) 🡘 (pointGuard t ⋏ P)).free := by
      rw [Bootstrapping.Semiformula.free_iff,Bootstrapping.Semiformula.free_iff,
        Bootstrapping.Semiformula.free_and,Bootstrapping.Semiformula.free_and]
      cl_prover
    exact TProof.all_imp_all_of_free hFree
  have h₁ := hi ⨀ h
  have h₂ := tprovable_all_iff_exs (T := (𝗣𝗔 : ArithmeticTheory)) (G ⋏ P) (pointGuard t ⋏ P) ⨀ h₁
  have h₃ := tprovable_exs_point_guard P t
  generalize (∃¹ (G ⋏ P)) = X at h₂ ⊢
  generalize (∃¹ (pointGuard t ⋏ P)) = Y at h₂ h₃
  generalize P.subst ![t] = Z at h₃ ⊢
  cl_prover [h₂,h₃]

end TruthLib.RigidityArithmeticUpper.SatBlock
