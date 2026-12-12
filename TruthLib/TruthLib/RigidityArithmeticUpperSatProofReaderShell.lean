import TruthLib.RigidityArithmeticUpperSatProofFrontArbitrary

/-! One existential shell covers the positive σ step and the negated π step, with a literal child formula of arbitrary internal depth. The child receives only the new word, the new environment and the old matrix. -/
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

noncomputable def sigmaNative (a : M) : Bootstrapping.Semiformula M ℒₒᵣ 3 :=
  ⟨sigmaReaderCode a,(reader_wellFormed a).1⟩

noncomputable def piNative (a : M) : Bootstrapping.Semiformula M ℒₒᵣ 3 :=
  ⟨piReaderCode a,(reader_wellFormed a).2⟩

noncomputable def nativePiAt (a v m : M) (e : Term M ℒₒᵣ) : Formula M ℒₒᵣ :=
  (piNative a).subst ![𝕹 v,e,𝕹 m]

noncomputable def polarityGuard (d : Bool) : ArithmeticSemisentence 6 :=
  if d then sigmaGuard else ∼piGuardNeg

def polarityBit (d : Bool) : M := if d then 0 else 1

theorem polarityGuard_iff (d : Bool) (z w u v e p : M) :
    (M ⊧/![z,w,u,v,e,p] (polarityGuard d)) ↔ Transition (polarityBit d) v e u w z := by
  cases d
  · simp [polarityGuard,polarityBit,piGuardNeg,transitionGraph_iff,Matrix.comp_vecCons'']
  · exact eval_sigmaGuard z w u v e p

noncomputable def nativeShell (d : Bool) (C : Bootstrapping.Semiformula M ℒₒᵣ 3) :
    Bootstrapping.Semiformula M ℒₒᵣ 3 :=
  ∃¹ ∃¹ ∃¹ ((⌜polarityGuard d⌝ : Bootstrapping.Semiformula M ℒₒᵣ 6) ⋏ stepBody C)

private theorem rawSigmaStep (G : ArithmeticSemisentence 6)
    (C : Bootstrapping.Semiformula M ℒₒᵣ 3) :
    sigmaStep ⌜G⌝ C.val = (∃¹ ∃¹ ∃¹ ((⌜G⌝ : Bootstrapping.Semiformula M ℒₒᵣ 6) ⋏ stepBody C)).val := by
  rw [Bootstrapping.Semiformula.val_exs,Bootstrapping.Semiformula.val_exs,
    Bootstrapping.Semiformula.val_exs,Bootstrapping.Semiformula.val_and,stepBody_val]
  rw [sigmaStep,Sentence.quote_eq]

private theorem rawPiStep (G : ArithmeticSemisentence 6)
    (C : Bootstrapping.Semiformula M ℒₒᵣ 3) :
    piStep ⌜G⌝ C.val = (∀¹ ∀¹ ∀¹ ((⌜G⌝ : Bootstrapping.Semiformula M ℒₒᵣ 6) ⋎ stepBody C)).val := by
  rw [Bootstrapping.Semiformula.val_all,Bootstrapping.Semiformula.val_all,
    Bootstrapping.Semiformula.val_all,Bootstrapping.Semiformula.val_or,stepBody_val]
  rw [piStep,Sentence.quote_eq]

theorem sigmaNative_step (a : M) :
    sigmaNative (a+1) = nativeShell true (piNative a) := by
  apply Bootstrapping.Semiformula.ext
  exact (sigmaReader_succ a).trans (rawSigmaStep sigmaGuard (piNative a))

private theorem negatedPiStep (G : ArithmeticSemisentence 6)
    (C : Bootstrapping.Semiformula M ℒₒᵣ 3) :
    ∼(∀¹ ∀¹ ∀¹ ((⌜G⌝ : Bootstrapping.Semiformula M ℒₒᵣ 6) ⋎ stepBody C)) =
      (∃¹ ∃¹ ∃¹ ((⌜∼G⌝ : Bootstrapping.Semiformula M ℒₒᵣ 6) ⋏ stepBody (∼C))) := by
  simp [stepBody]

theorem piNative_negative_step (a : M) :
    ∼piNative (a+1) = nativeShell false (∼sigmaNative a) := by
  have h : piNative (a+1) = ∀¹ ∀¹ ∀¹
      ((⌜piGuardNeg⌝ : Bootstrapping.Semiformula M ℒₒᵣ 6) ⋎ stepBody (sigmaNative a)) := by
    apply Bootstrapping.Semiformula.ext
    exact (piReader_succ a).trans (rawPiStep piGuardNeg (sigmaNative a))
  rw [h]
  exact negatedPiStep piGuardNeg (sigmaNative a)

noncomputable def nativeShellAt (d : Bool) (C : Bootstrapping.Semiformula M ℒₒᵣ 3)
    (v m : M) (e : Term M ℒₒᵣ) : Formula M ℒₒᵣ :=
  (nativeShell d C).subst ![𝕹 v,e,𝕹 m]

noncomputable def shellGuardAt (d : Bool) (v m : M) (e z w u : Term M ℒₒᵣ) : Formula M ℒₒᵣ :=
  (⌜polarityGuard d⌝ : Bootstrapping.Semiformula M ℒₒᵣ 6).subst ![z,w,u,𝕹 v,e,𝕹 m]

noncomputable def shellFrame (A : Bootstrapping.Semiformula M ℒₒᵣ 6)
    (v m : M) (e : Term M ℒₒᵣ) : Bootstrapping.Semiformula M ℒₒᵣ 3 :=
  A.subst (Bootstrapping.SemitermVec.q (Bootstrapping.SemitermVec.q
    (Bootstrapping.SemitermVec.q ![𝕹 v,e,𝕹 m])))

theorem nativeShellAt_frame (d : Bool) (C : Bootstrapping.Semiformula M ℒₒᵣ 3)
    (v m : M) (e : Term M ℒₒᵣ) :
    nativeShellAt d C v m e = ∃¹ ∃¹ ∃¹
      (shellFrame ⌜polarityGuard d⌝ v m e ⋏ shellFrame (stepBody C) v m e) := by
  simp only [nativeShellAt,nativeShell,Bootstrapping.Semiformula.substs_ex,
    Bootstrapping.Semiformula.substs_and,shellFrame]

private theorem shellEmptySubst (e : Term M ℒₒᵣ) (w : Bootstrapping.SemitermVec M ℒₒᵣ 0 0) :
    e.subst w = e := by rw [show w = ![] from Subsingleton.elim _ _]; simp

theorem shellFrame_guardAt (d : Bool) (v m : M) (e z w u : Term M ℒₒᵣ) :
    (shellFrame ⌜polarityGuard d⌝ v m e).subst ![z,w,u] = shellGuardAt d v m e z w u := by
  simp [shellFrame,shellGuardAt,Bootstrapping.Semiformula.substs_substs,
    Bootstrapping.SemitermVec.q,Matrix.vecHead,Matrix.vecTail,
    Bootstrapping.Semiterm.bShift_substs_succ,shellEmptySubst]

theorem shellFrame_childAt (C : Bootstrapping.Semiformula M ℒₒᵣ 3) (v m : M)
    (e z w u : Term M ℒₒᵣ) :
    (shellFrame (stepBody C) v m e).subst ![z,w,u] = C.subst ![w,z,𝕹 m] := by
  simp [shellFrame,stepBody,Bootstrapping.Semiformula.substs_substs,
    Bootstrapping.SemitermVec.q,Matrix.vecHead,Matrix.vecTail]

theorem shellFrame_shift (A : Bootstrapping.Semiformula M ℒₒᵣ 6)
    (v m : M) (e : Term M ℒₒᵣ) :
    (shellFrame A v m e).shift = shellFrame A.shift v m e.shift := by
  simp [shellFrame,Bootstrapping.Semiformula.shift_substs,Bootstrapping.SemitermVec.q,
    Matrix.vecHead,Matrix.vecTail,Bootstrapping.Semiterm.bShift_shift_comm]

end TruthLib.RigidityArithmeticUpper.SatBlock
