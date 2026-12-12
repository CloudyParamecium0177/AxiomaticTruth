import TruthLib.RigidityArithmeticUpperSatProofMergeClosed

/-! Native PA equivalence with all ambient slots opened at the actual fvar vector. This does not identify the semantic values of two codes in a chosen reader. -/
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

def NativeOpenIff (n p q : M) : Prop :=
  Provable (𝗣𝗔 : ArithmeticTheory)
    (iff ℒₒᵣ (subst ℒₒᵣ (fvarVec n) p) (subst ℒₒᵣ (fvarVec n) q))

noncomputable def openedNative {n p : M} (hp : IsSemiformula ℒₒᵣ n p) :
    Formula M ℒₒᵣ := ⟨_,hp.subst (isSemitermVec_fvarVec n 0)⟩

theorem nativeOpenIff_typed {n p q : M} (hp : IsSemiformula ℒₒᵣ n p)
    (hq : IsSemiformula ℒₒᵣ n q) :
    NativeOpenIff n p q ↔
      (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ openedNative hp 🡘 openedNative hq :=
  by rw [tprovable_iff_provable,Bootstrapping.Semiformula.val_iff]; rfl

theorem NativeOpenIff.refl {n p : M} (hp : IsSemiformula ℒₒᵣ n p) : NativeOpenIff n p p := by
  rw [nativeOpenIff_typed hp hp]
  generalize openedNative hp = P
  cl_prover

theorem NativeOpenIff.chain {n p q r : M} (h : NativeOpenIff n p q) (g : NativeOpenIff n q r)
    (hp : IsSemiformula ℒₒᵣ n p) (hq : IsSemiformula ℒₒᵣ n q) (hr : IsSemiformula ℒₒᵣ n r) :
    NativeOpenIff n p r := by
  rw [nativeOpenIff_typed hp hq] at h
  rw [nativeOpenIff_typed hq hr] at g
  rw [nativeOpenIff_typed hp hr]
  generalize openedNative hp = P at h ⊢
  generalize openedNative hq = Q at h g
  generalize openedNative hr = R at g ⊢
  cl_prover [h,g]

theorem NativeOpenIff.closed {p q : M} (h : NativeOpenIff 0 p q)
    (hp : IsSemiformula ℒₒᵣ 0 p) (hq : IsSemiformula ℒₒᵣ 0 q) :
    Provable (𝗣𝗔 : ArithmeticTheory) (iff ℒₒᵣ p q) := by
  unfold NativeOpenIff at h
  rwa [fvarVec_zero,subst_eq_self hp (IsSemitermVec.nil 0) (by simp),
    subst_eq_self hq (IsSemitermVec.nil 0) (by simp)] at h

theorem frontierBoolCode_typed {n p q : M} (d : Bool) (hp : IsSemiformula ℒₒᵣ n p)
    (hq : IsSemiformula ℒₒᵣ n q) : IsSemiformula ℒₒᵣ n (frontierBoolCode d p q) := by
  cases d <;> simp [frontierBoolCode,hp,hq]

theorem openedNative_boolean {n p q : M} (d : Bool) (hp : IsSemiformula ℒₒᵣ n p)
    (hq : IsSemiformula ℒₒᵣ n q) :
    openedNative (frontierBoolCode_typed d hp hq) = mergeTypedBool d (openedNative hp) (openedNative hq) := by
  apply Bootstrapping.Semiformula.ext
  cases d
  · exact substs_or hp.isUFormula hq.isUFormula
  · exact substs_and hp.isUFormula hq.isUFormula

theorem NativeOpenIff.boolean {n p q r s : M} (h : NativeOpenIff n p r) (g : NativeOpenIff n q s)
    (d : Bool) (hp : IsSemiformula ℒₒᵣ n p) (hq : IsSemiformula ℒₒᵣ n q)
    (hr : IsSemiformula ℒₒᵣ n r) (hs : IsSemiformula ℒₒᵣ n s) :
    NativeOpenIff n (frontierBoolCode d p q) (frontierBoolCode d r s) := by
  rw [nativeOpenIff_typed hp hr] at h
  rw [nativeOpenIff_typed hq hs] at g
  rw [nativeOpenIff_typed (frontierBoolCode_typed d hp hq) (frontierBoolCode_typed d hr hs),
    openedNative_boolean d hp hq,openedNative_boolean d hr hs]
  generalize openedNative hp = P at h ⊢
  generalize openedNative hq = Q at g ⊢
  generalize openedNative hr = R at h ⊢
  generalize openedNative hs = S at g ⊢
  cases d <;> simp only [mergeTypedBool,Bool.false_eq_true,ite_false,ite_true] <;> cl_prover [h,g]

theorem NativeOpenIff.sigmaMerge {n a b : M} (d : Bool) (ha : View n a) (hb : View n b) :
    NativeOpenIff n (frontierBoolCode d (viewCode a) (viewCode b)) (viewCode (sigJoin d n a b)) := by
  have hl : IsSemiformula ℒₒᵣ (len (π₁ a)+n) (π₂ a) := by rw [add_comm]; exact ha.2.2
  have hr : IsSemiformula ℒₒᵣ (len (π₁ b)+n) (π₂ b) := by rw [add_comm]; exact hb.2.2
  simp only [NativeOpenIff,viewCode,sigJoin,joinData,pi₁_pair,pi₂_pair]
  cases d
  · exact provable_native_mergedOr hl hr
  · exact provable_native_mergedAnd hl hr

end TruthLib.RigidityArithmeticUpper.SatBlock
