import TruthLib.RigidityArithmeticUpperSatProofPeelClaim

/-! Reverse matched step. The successful packed guard produces an actual outer witness, decoding witness and shorter tuple. The native child is not changed or interpreted semantically. -/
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

private theorem peel_prop_consume {A D G P Q X : Formula M ℒₒᵣ}
    (h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ D 🡒 (A 🡘 Q))
    (g : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ G 🡒 P 🡒 Q)
    (f : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ A 🡒 X) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (D ⋏ G) 🡒 P 🡒 X := by
  cl_prover [h,g,f]

theorem PeelValid.consume (h : PeelValid d C v m B t) (hc : C.shift=C)
    (z w : Term M ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (∃¹ ∃¹ ∃¹ peelSplitMatrix d v m t z w) 🡒
      C.subst ![w,z,𝕹 m] 🡒 (∃¹ B) := by
  let a := nativeFreshNames (M:=M) 3
  have ha : nativeFreshNames (M:=M) 3 = ![a 0,a 1,a 2] := by
    apply funext
    simp [Fin.forall_fin_succ,a]
  apply tprovable_exsItr_imp_of_free (k:=3)
  change (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
    ((Bootstrapping.Semiformula.shift^[3] _).subst (nativeFreshNames 3)) 🡒 _
  rw [ha]
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,peelSplitMatrix_shift,
    peelSplitMatrix_subst,Bootstrapping.Semiformula.shift_imp,Bootstrapping.Semiformula.shift_exs,
    Bootstrapping.Semiformula.shift_substs,hc]
  have hi := (((h.shifted hc).shifted hc).shifted hc).atTerms (a 2) (a 1)
  have hg := tprovable_shell_intro d C v m (a 1) z.shift.shift.shift w.shift.shift.shift (a 0)
  have hx := TProof.subst_imp_exs (T:=(𝗣𝗔 : ArithmeticTheory)) B.shift.shift.shift (a 2)
  simpa [Matrix.vecHead,Matrix.vecTail] using peel_prop_consume hi hg hx

private theorem peel_prop_reverse {A D G P X : Formula M ℒₒᵣ}
    (h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ D 🡒 G 🡒 A)
    (g : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ A 🡒 P 🡒 X) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ G 🡒 P 🡒 D 🡒 X := by
  cl_prover [h,g]

theorem PeelValid.reverseStep (h : PeelValid d C v m B t) (hc : C.shift=C)
    (e : Term M ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeShellAt d C (peelHead d v) m e 🡒
      nativeDecode e t 🡒 (∃¹ B) := by
  apply tprovable_shell_elim d hc
  let a := nativeFreshNames (M:=M) 3
  have hs := tprovable_peel_split d v m e.shift.shift.shift t.shift.shift.shift (a 0) (a 1) (a 2)
  have hq := (((h.shifted hc).shifted hc).shifted hc).consume hc (a 0) (a 1)
  simp only [Bootstrapping.Semiformula.shift_imp,nativeDecode_shift,Bootstrapping.Semiformula.shift_exs]
  exact peel_prop_reverse hs hq

end TruthLib.RigidityArithmeticUpper.SatBlock
