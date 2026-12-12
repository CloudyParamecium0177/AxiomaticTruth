import TruthLib.RigidityArithmeticUpperSatProofGuard

/-! The PA proof code for replacing a fixed number of coordinates
in an arbitrary native formula. The proof is conditional on the
literal conjunction of term equalities, not external term values. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def pointEqualities : (n : ℕ) → (w z : Bootstrapping.SemitermVec M ℒₒᵣ n 0) → Formula M ℒₒᵣ
  | 0, _, _ => ⊤
  | n+1,w,z => (w 0 ≐ z 0) ⋏ pointEqualities n (Matrix.vecTail w) (Matrix.vecTail z)

private theorem point_subst_head {n : ℕ} (P : Bootstrapping.Semiformula M ℒₒᵣ (n+1))
    (t : Term M ℒₒᵣ) (w : Bootstrapping.SemitermVec M ℒₒᵣ n 0) :
    (P.subst (Bootstrapping.SemitermVec.q w)).subst ![t] = P.subst (t :> w) :=
  Bootstrapping.Semiformula.substs_q_substs_single _ _ _

private theorem point_subst_tail {n : ℕ} (P : Bootstrapping.Semiformula M ℒₒᵣ (n+1))
    (t : Term M ℒₒᵣ) (w : Bootstrapping.SemitermVec M ℒₒᵣ n 0) :
    (P.subst ((t.subst ![]) :> fun i => Bootstrapping.Semiterm.bvar i)).subst w =
      P.subst (t :> w) := by
  rw [Bootstrapping.Semiformula.substs_substs]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero =>
    change (t.subst (![] : Bootstrapping.SemitermVec M ℒₒᵣ 0 n)).subst w = t
    rw [Bootstrapping.Semiterm.substs_substs]
    simp
  | succ j => simp

theorem tprovable_point_rep {n : ℕ} (P : Bootstrapping.Semiformula M ℒₒᵣ (n+1))
    (a b : Term M ℒₒᵣ) (w : Bootstrapping.SemitermVec M ℒₒᵣ n 0) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (a ≐ b) 🡒
      (P.subst (a :> w) 🡘 P.subst (b :> w)) := by
  let Q := P.subst (Bootstrapping.SemitermVec.q w)
  have ha := Bootstrapping.Arithmetic.replace (𝗣𝗔 : ArithmeticTheory) Q a b
  have hb := Bootstrapping.Arithmetic.replace (𝗣𝗔 : ArithmeticTheory) Q b a
  rw [←point_subst_head P a w,←point_subst_head P b w]
  have hS : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (a ≐ b) 🡒 (b ≐ a) :=
    tprovable_equal_symm_imp (𝗣𝗔 : ArithmeticTheory) a b
  generalize Q.subst ![a] = X at ha hb ⊢
  generalize Q.subst ![b] = Y at ha hb ⊢
  generalize (a ≐ b) = A at ha hS ⊢
  generalize (b ≐ a) = B at hb hS
  cl_prover [ha,hb,hS]

theorem tprovable_point_equalities {n : ℕ} (P : Bootstrapping.Semiformula M ℒₒᵣ n)
    (w z : Bootstrapping.SemitermVec M ℒₒᵣ n 0) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ pointEqualities n w z 🡒 (P.subst w 🡘 P.subst z) := by
  induction n with
  | zero =>
    have e : w=z := Subsingleton.elim _ _
    rw [e]
    generalize P.subst z = X
    cl_prover
  | succ n ih =>
    let w' : Bootstrapping.SemitermVec M ℒₒᵣ n 0 := Matrix.vecTail w
    let z' : Bootstrapping.SemitermVec M ℒₒᵣ n 0 := Matrix.vecTail z
    have hw : w 0 :> w' = w := Matrix.cons_head_tail w
    have hz : z 0 :> z' = z := Matrix.cons_head_tail z
    have hh := tprovable_point_rep P (w 0) (z 0) w'
    rw [hw] at hh
    have ht := ih (P.subst (((z 0).subst ![]) :> fun i : Fin n => Bootstrapping.Semiterm.bvar i)) w' z'
    rw [point_subst_tail,point_subst_tail,hz] at ht
    change (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      ((w 0 ≐ z 0) ⋏ pointEqualities n w' z') 🡒 (P.subst w 🡘 P.subst z)
    generalize P.subst w = X at hh ⊢
    generalize P.subst (z 0 :> w') = Y at hh ht
    generalize P.subst z = Z at ht ⊢
    generalize (w 0 ≐ z 0) = A at hh ⊢
    generalize pointEqualities n w' z' = B at ht ⊢
    cl_prover [hh,ht]

end TruthLib.RigidityArithmeticUpper.SatBlock
