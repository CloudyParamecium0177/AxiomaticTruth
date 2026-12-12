import TruthLib.RigidityArithmeticUpperSatProofPeelSplit

/-! Open one literal user binder and the single decoder output. The induction hypothesis is generalized explicitly and can then be specialized after any necessary eigenvariable shifts. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 550000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def peelClaim (d : Bool) (C : Bootstrapping.Semiformula M ℒₒᵣ 3)
    (v m : M) (B : Bootstrapping.Semiformula M ℒₒᵣ 1) (t : Term M ℒₒᵣ) :
    Bootstrapping.Semiformula M ℒₒᵣ 2 :=
  (⌜decGraph.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst
    ![Bootstrapping.Semiterm.bvar 0,pTerm (Bootstrapping.Semiterm.bvar 1) t.bShift.bShift] 🡒
    (B.subst ![Bootstrapping.Semiterm.bvar 1] 🡘
      (nativeShell d C).subst ![𝕹 v,Bootstrapping.Semiterm.bvar 0,𝕹 m])

def PeelValid (d : Bool) (C : Bootstrapping.Semiformula M ℒₒᵣ 3)
    (v m : M) (B : Bootstrapping.Semiformula M ℒₒᵣ 1) (t : Term M ℒₒᵣ) : Prop :=
  (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ ∀¹ ∀¹ peelClaim d C v m B t

theorem pTerm_shift_pair (x t : Term M ℒₒᵣ) : (pTerm x t).shift = pTerm x.shift t.shift := by
  simp [pTerm]

theorem peelClaim_shift {C : Bootstrapping.Semiformula M ℒₒᵣ 3} (d : Bool) (hc : C.shift=C)
    (v m : M) (B : Bootstrapping.Semiformula M ℒₒᵣ 1) (t : Term M ℒₒᵣ) :
    (peelClaim d C v m B t).shift = peelClaim d C v m B.shift t.shift := by
  simp [peelClaim,Bootstrapping.Semiformula.shift_substs,nativeShell_shift d hc,typed_quote_shift,
    Matrix.vecHead,Matrix.vecTail,Bootstrapping.Semiterm.bShift_shift_comm,pTerm]

theorem PeelValid.shifted {d : Bool} {C : Bootstrapping.Semiformula M ℒₒᵣ 3}
    {v m : M} {B : Bootstrapping.Semiformula M ℒₒᵣ 1} {t : Term M ℒₒᵣ}
    (h : PeelValid d C v m B t) (hc : C.shift=C) : PeelValid d C v m B.shift t.shift := by
  unfold PeelValid at *
  simpa only [Bootstrapping.Semiformula.shift_all,peelClaim_shift d hc] using TProof.shift! h

private theorem claimEmptySubst (e : Term M ℒₒᵣ) (w : Bootstrapping.SemitermVec M ℒₒᵣ 0 0) :
    e.subst w = e := by rw [show w = ![] from Subsingleton.elim _ _]; simp

theorem peelClaim_subst (d : Bool) (C : Bootstrapping.Semiformula M ℒₒᵣ 3)
    (v m : M) (B : Bootstrapping.Semiformula M ℒₒᵣ 1) (t x y : Term M ℒₒᵣ) :
    (peelClaim d C v m B t).subst ![y,x] =
      (nativeDecode y (pTerm x t) 🡒 (B.subst ![x] 🡘 nativeShellAt d C v m y)) := by
  simp [peelClaim,nativeDecode,nativeShellAt,pTerm,Bootstrapping.Semiformula.substs_substs,
    Bootstrapping.Semiterm.bShift_substs_succ,claimEmptySubst,Matrix.vecHead,Matrix.vecTail]

theorem PeelValid.atTerms {d : Bool} {C : Bootstrapping.Semiformula M ℒₒᵣ 3}
    {v m : M} {B : Bootstrapping.Semiformula M ℒₒᵣ 1} {t : Term M ℒₒᵣ}
    (h : PeelValid d C v m B t) (x y : Term M ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeDecode y (pTerm x t) 🡒
      (B.subst ![x] 🡘 nativeShellAt d C v m y) := by
  rw [←peelClaim_subst]
  exact TProof.allItr_specialize (T:=(𝗣𝗔 : ArithmeticTheory)) (k:=2) (peelClaim d C v m B t) ![y,x] ⨀ h

theorem peelValid_of_open {d : Bool} {C : Bootstrapping.Semiformula M ℒₒᵣ 3}
    {v m : M} {B : Bootstrapping.Semiformula M ℒₒᵣ 1} {t : Term M ℒₒᵣ} (hc : C.shift=C)
    (h : let z := nativeFreshNames (M:=M) 2
         (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeDecode (z 0) (pTerm (z 1) t.shift.shift) 🡒
           (B.shift.shift.subst ![z 1] 🡘 nativeShellAt d C v m (z 0))) :
    PeelValid d C v m B t := by
  unfold PeelValid
  let z := nativeFreshNames (M:=M) 2
  have hz : nativeFreshNames (M:=M) 2 = ![z 0,z 1] := by
    apply funext
    simp [Fin.forall_fin_succ,z]
  have g : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      Bootstrapping.Semiformula.shift^[2] (⊤ : Formula M ℒₒᵣ) 🡒
      (Bootstrapping.Semiformula.shift^[2] (peelClaim d C v m B t)).subst (nativeFreshNames 2) := by
    rw [hz]
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,peelClaim_shift d hc,peelClaim_subst]
    exact C_of_conseq h
  exact TProof.allItr_generalize_imp (k:=2) g ⨀ (by simp)

end TruthLib.RigidityArithmeticUpper.SatBlock
