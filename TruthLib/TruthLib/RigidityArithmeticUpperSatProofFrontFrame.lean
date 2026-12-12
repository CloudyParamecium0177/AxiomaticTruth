import TruthLib.RigidityArithmeticUpperSatProofFrontUnique

/-! Eliminate the two existential witnesses of the literal front end at arbitrary internal cutoff, preserving the exact nonstandard reader payload and assignment term. -/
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

noncomputable def nativeSatAt (a p : M) (e : Term M ℒₒᵣ) : Formula M ℒₒᵣ :=
  (satSemiformula a).subst ![𝕹 p,e]

noncomputable def nativeSigmaAt (a v m : M) (e : Term M ℒₒᵣ) : Formula M ℒₒᵣ :=
  (⟨sigmaReaderCode a,(reader_wellFormed a).1⟩ : Bootstrapping.Semiformula M ℒₒᵣ 3).subst
    ![𝕹 v,e,𝕹 m]

noncomputable def frontFrame (a p : M) (e : Term M ℒₒᵣ) : Bootstrapping.Semiformula M ℒₒᵣ 2 :=
  (satFrontBody a).subst (Bootstrapping.SemitermVec.q (Bootstrapping.SemitermVec.q ![𝕹 p,e]))

noncomputable def payloadFrame (a p : M) (e : Term M ℒₒᵣ) : Bootstrapping.Semiformula M ℒₒᵣ 2 :=
  (satReadingBody a).subst (Bootstrapping.SemitermVec.q (Bootstrapping.SemitermVec.q ![𝕹 p,e]))

theorem nativeSatAt_frame (a p : M) (e : Term M ℒₒᵣ) :
    nativeSatAt a p e = ∃¹ ∃¹ (frontFrame a p e ⋏ payloadFrame a p e) := by
  have h : satSemiformula a = ∃¹ ∃¹ (satFrontBody a ⋏ satReadingBody a) := by
    apply Bootstrapping.Semiformula.ext
    simp [satSemiformula_val,satCode,satFrontBody_val,satReadingBody_val]
  rw [nativeSatAt,h,Bootstrapping.Semiformula.substs_ex,Bootstrapping.Semiformula.substs_ex,
    Bootstrapping.Semiformula.substs_and]
  rfl

private theorem emptySubst (e : Term M ℒₒᵣ) (w : Bootstrapping.SemitermVec M ℒₒᵣ 0 0) : e.subst w = e := by
  rw [show w = ![] from Subsingleton.elim _ _]
  simp

theorem frontFrame_at (a p : M) (e v m : Term M ℒₒᵣ) :
    (frontFrame a p e).subst ![m,v] = nativeFrontAt a p v m e := by
  simp [frontFrame,satFrontBody,nativeFrontAt,Bootstrapping.Semiformula.substs_substs,
    Bootstrapping.SemitermVec.q,Matrix.vecHead,Matrix.vecTail,Bootstrapping.Semiterm.bShift_substs_succ,emptySubst]

theorem payloadFrame_at (a p v m : M) (e : Term M ℒₒᵣ) :
    (payloadFrame a p e).subst ![𝕹 m,𝕹 v] = nativeSigmaAt a v m e := by
  simp [payloadFrame,satReadingBody,nativeSigmaAt,Bootstrapping.Semiformula.substs_substs,
    Bootstrapping.SemitermVec.q,Matrix.vecHead,Matrix.vecTail,Bootstrapping.Semiterm.bShift_substs_succ,emptySubst]

theorem frontFrame_shift (a p : M) (e : Term M ℒₒᵣ) :
    (frontFrame a p e).shift = frontFrame a p e.shift := by
  simp [frontFrame,satFrontBody,Bootstrapping.Semiformula.substs_substs,
    Bootstrapping.Semiformula.shift_substs,typed_quote_shift,Bootstrapping.SemitermVec.q,
    Matrix.vecHead,Matrix.vecTail,Bootstrapping.Semiterm.bShift_shift_comm]

theorem tprovable_frontFrame_free {a p v m : M} {e : Term M ℒₒᵣ}
    (hf : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeFrontAt a p (𝕹 v) (𝕹 m) e) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      ((Bootstrapping.Semiformula.shift^[2] (frontFrame a p e)).subst (nativeFreshNames 2)) 🡒
        pointEqualities 2 (nativeFreshNames 2) (Bootstrapping.Semiterm.shift^[2] ⨟ ![𝕹 m,𝕹 v]) := by
  let z := nativeFreshNames (M:=M) 2
  have hz : nativeFreshNames (M:=M) 2 = ![z 0,z 1] := by
    apply funext
    simp [Fin.forall_fin_succ,z]
  have hs := tprovable_nativeFront_shift (tprovable_nativeFront_shift hf)
  have h := tprovable_nativeFront_unique a p e.shift.shift (𝕹 v) (𝕹 m) (z 1) (z 0) ⨀ hs
  rw [hz,Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_zero_apply,
    frontFrame_shift,frontFrame_shift,frontFrame_at]
  simpa [pointEqualities,Function.iterate_succ_apply',Matrix.vecHead,Matrix.vecTail] using h

theorem tprovable_nativeSatAt_reader {a p v m : M} {e : Term M ℒₒᵣ}
    (hf : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeFrontAt a p (𝕹 v) (𝕹 m) e) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeSatAt a p e 🡘 nativeSigmaAt a v m e := by
  have h := tprovable_guarded_exs_block (k:=2) (frontFrame a p e) (payloadFrame a p e)
    ![𝕹 m,𝕹 v] (tprovable_frontFrame_free hf) (by rw [frontFrame_at]; exact hf)
  rw [nativeSatAt_frame,←payloadFrame_at a p v m e]
  exact h

end TruthLib.RigidityArithmeticUpper.SatBlock
