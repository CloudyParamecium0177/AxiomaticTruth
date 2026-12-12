import TruthLib.RigidityArithmeticUpperSatProofPeelForward

/-! An arithmetically expressible proof invariant for variable-arity readers. Only one new eigenvariable stands for the decoded raw environment; every original free slot is shifted once, avoiding capture. -/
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

noncomputable def freshZero (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : Term M ℒₒᵣ :=
  Bootstrapping.Semiterm.fvar 0

def TypedRead (n v m : M) (A : Formula M ℒₒᵣ) (R : Bootstrapping.Semiformula M ℒₒᵣ 3) : Prop :=
  (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeDecode (freshZero M) (assignment n).shift 🡒
    (A.shift 🡘 R.subst ![𝕹 v,freshZero M,𝕹 m])

def NativeRead (n p v m r : M) : Prop :=
  Provable (𝗣𝗔 : ArithmeticTheory) (imp ℒₒᵣ
    (subst ℒₒᵣ ?[^&0,termShift ℒₒᵣ (assignmentCode n)] (⌜decGraph.val⌝ : M))
    (iff ℒₒᵣ (shift ℒₒᵣ (subst ℒₒᵣ (fvarVec n) p))
      (subst ℒₒᵣ ?[numeral v,^&0,numeral m] r)))

theorem nativeRead_iff {n p v m : M} (hp : IsSemiformula ℒₒᵣ n p)
    (R : Bootstrapping.Semiformula M ℒₒᵣ 3) :
    NativeRead n p v m R.val ↔ TypedRead n v m (openedNative hp) R := by
  change _ ↔ (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ rawTupleDec 0 (assignment n).shift 🡒 _
  simp only [tprovable_iff_provable,Bootstrapping.Semiformula.val_imp,rawTupleDec_val,
    Bootstrapping.Semiformula.val_iff,Bootstrapping.Semiformula.val_shift,Bootstrapping.Semiterm.val_shift,
    val_assignment]
  rfl

theorem TypedRead.negated {n v m : M} {A : Formula M ℒₒᵣ} {R : Bootstrapping.Semiformula M ℒₒᵣ 3}
    (h : TypedRead n v m A R) : TypedRead n v m (∼A) (∼R) := by
  unfold TypedRead at *
  rw [Bootstrapping.Semiformula.shift_neg,Bootstrapping.Semiformula.substs_neg]
  generalize nativeDecode (freshZero M) (assignment n).shift = D at h ⊢
  generalize A.shift = P at h ⊢
  generalize R.subst ![𝕹 v,freshZero M,𝕹 m] = Q at h ⊢
  cl_prover [h]

theorem TypedRead.replace {n v m : M} {A : Formula M ℒₒᵣ}
    {R S : Bootstrapping.Semiformula M ℒₒᵣ 3} (h : TypedRead n v m A R)
    (he : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ R.subst ![𝕹 v,freshZero M,𝕹 m] 🡘
      S.subst ![𝕹 v,freshZero M,𝕹 m]) : TypedRead n v m A S := by
  unfold TypedRead at *
  generalize nativeDecode (freshZero M) (assignment n).shift = D at h ⊢
  generalize A.shift = P at h ⊢
  generalize R.subst ![𝕹 v,freshZero M,𝕹 m] = Q at h he
  generalize S.subst ![𝕹 v,freshZero M,𝕹 m] = U at he ⊢
  cl_prover [h,he]

theorem TypedRead.shellBind {n v m : M} {d : Bool}
    {B : Bootstrapping.Semiformula M ℒₒᵣ 1} {C : Bootstrapping.Semiformula M ℒₒᵣ 3}
    (h : TypedRead (n+1) v m B.free (nativeShell d C)) (hc : C.shift=C) :
    TypedRead n (peelHead d v) m (∃¹ B) (nativeShell d C) := by
  have hh : PeelValid d C v m B (assignment n) := by
    apply peelValid_of_open hc
    unfold TypedRead at h
    rw [assignment_succ,pTerm_shift_pair,Bootstrapping.Semiformula.free,
      Bootstrapping.Semiformula.shift_substs] at h
    simpa [nativeFreshNames,freshZero,nativeShellAt,Matrix.vecHead,Matrix.vecTail,
      Matrix.constant_eq_singleton] using h
  unfold TypedRead
  rw [Bootstrapping.Semiformula.shift_exs]
  exact (hh.shifted hc).step hc (freshZero M)

theorem sigmaNative_shift (a : M) : (sigmaNative a).shift = sigmaNative a := by
  apply Bootstrapping.Semiformula.ext
  exact (reader_closed a).1.shift_eq

theorem piNative_shift (a : M) : (piNative a).shift = piNative a := by
  apply Bootstrapping.Semiformula.ext
  exact (reader_closed a).2.shift_eq

end TruthLib.RigidityArithmeticUpper.SatBlock
