import TruthLib.RigidityArithmeticUpperSatProofPeelReverse

/-! Forward matched step. A new coordinate contributes its own existentially decoded value. Combining both directions gives an internal PA proof, not a semantic condition on the child. -/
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

variable {d : Bool} {C : Bootstrapping.Semiformula M ℒₒᵣ 3}
  {v m : M} {B : Bootstrapping.Semiformula M ℒₒᵣ 1} {t : Term M ℒₒᵣ}

private theorem peel_prop_extend {A D E G P X : Formula M ℒₒᵣ}
    (h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ D 🡒 E 🡒 G 🡒 A)
    (g : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ A 🡒 P 🡒 X) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ G 🡒 P 🡒 D 🡒 E 🡒 X := by
  cl_prover [h,g]

theorem tprovable_increase_shell (d : Bool) (hc : C.shift=C) (v m : M)
    (e t x y : Term M ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeShellAt d C v m y 🡒 nativeDecode e t 🡒
      nativeDecode y (pTerm x t) 🡒 nativeShellAt d C (peelHead d v) m e := by
  apply tprovable_shell_elim d hc
  let a := nativeFreshNames (M:=M) 3
  have hs := tprovable_peel_extend d v m e.shift.shift.shift t.shift.shift.shift
    x.shift.shift.shift y.shift.shift.shift (a 0) (a 1) (a 2)
  have hi := tprovable_shell_intro_tuple d hc (peelHead d v) m e.shift.shift.shift (a 0) (a 1)
  simp only [Bootstrapping.Semiformula.shift_imp,nativeDecode_shift,pTerm_shift_pair,nativeShellAt_shift d hc]
  exact peel_prop_extend hs hi

noncomputable def nativeDecWitness (t : Term M ℒₒᵣ) : Bootstrapping.Semiformula M ℒₒᵣ 1 :=
  (⌜decGraph.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst
    ![Bootstrapping.Semiterm.bvar 0,t.bShift]

theorem nativeDecWitness_free (t : Term M ℒₒᵣ) :
    (nativeDecWitness t).free = nativeDecode (Bootstrapping.Semiterm.fvar 0) t.shift := by
  simp [nativeDecWitness,nativeDecode,Bootstrapping.Semiformula.free,
    Bootstrapping.Semiformula.shift_substs,Bootstrapping.Semiformula.substs_substs,typed_quote_shift,
    ←Bootstrapping.Semiterm.bShift_shift_comm,Matrix.vecHead,Matrix.vecTail]

theorem tprovable_decWitness (t : Term M ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ ∃¹ nativeDecWitness t := by
  let F : ArithmeticSemisentence 1 := “t. ∃ e, !decGraph.val e t”
  have h := tprovable_subst_of_PA_models (F:=F) (by
    intro W _ _ a
    simp [F,Matrix.comp_vecCons'']) (![t] : Bootstrapping.SemitermVec M ℒₒᵣ 1 0)
  simpa [F,nativeDecWitness,typed_quote_rew_subst,Bootstrapping.Semiformula.substs_substs,
    Bootstrapping.SemitermVec.q,Matrix.vecHead,Matrix.vecTail] using h

private theorem peel_prop_forward {A D E P X : Formula M ℒₒᵣ}
    (h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ E 🡒 (A 🡘 P))
    (g : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ P 🡒 D 🡒 E 🡒 X) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ E 🡒 A 🡒 D 🡒 X := by
  cl_prover [h,g]

theorem PeelValid.extendAt (h : PeelValid d C v m B t) (hc : C.shift=C)
    (e x : Term M ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ B.subst ![x] 🡒 nativeDecode e t 🡒
      nativeShellAt d C (peelHead d v) m e := by
  have g : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (∃¹ nativeDecWitness (pTerm x t)) 🡒
      B.subst ![x] 🡒 nativeDecode e t 🡒 nativeShellAt d C (peelHead d v) m e := by
    apply TProof.exs_imp_of_free
    rw [nativeDecWitness_free,pTerm_shift_pair,Bootstrapping.Semiformula.shift_imp,
      Bootstrapping.Semiformula.shift_imp,Bootstrapping.Semiformula.shift_substs,nativeDecode_shift,
      nativeShellAt_shift d hc]
    let y := (Bootstrapping.Semiterm.fvar 0 : Term M ℒₒᵣ)
    have hi := (h.shifted hc).atTerms x.shift y
    have hu := tprovable_increase_shell d hc v m e.shift t.shift x.shift y
    simpa [Matrix.vecHead,Matrix.vecTail,Matrix.constant_eq_singleton] using peel_prop_forward hi hu
  exact g ⨀ tprovable_decWitness (pTerm x t)

theorem PeelValid.forwardStep (h : PeelValid d C v m B t) (hc : C.shift=C)
    (e : Term M ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (∃¹ B) 🡒 nativeDecode e t 🡒
      nativeShellAt d C (peelHead d v) m e := by
  apply TProof.exs_imp_of_free
  rw [Bootstrapping.Semiformula.shift_imp,nativeDecode_shift,nativeShellAt_shift d hc]
  exact (h.shifted hc).extendAt hc e.shift (Bootstrapping.Semiterm.fvar 0)

theorem PeelValid.step (h : PeelValid d C v m B t) (hc : C.shift=C)
    (e : Term M ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeDecode e t 🡒
      ((∃¹ B) 🡘 nativeShellAt d C (peelHead d v) m e) := by
  have hf := h.forwardStep hc e
  have hr := h.reverseStep hc e
  generalize (∃¹ B) = P at hf hr ⊢
  generalize nativeDecode e t = G at hf hr ⊢
  generalize nativeShellAt d C (peelHead d v) m e = Q at hf hr ⊢
  cl_prover [hf,hr]

end TruthLib.RigidityArithmeticUpper.SatBlock
