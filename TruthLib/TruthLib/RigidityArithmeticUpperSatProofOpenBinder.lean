import TruthLib.RigidityArithmeticUpperSatProofOpenNative

/-! Native proof transfer across the binding, polarity, and dummy-prefix operations used by the compiler. The free eigenvariable step uses the upstream substitution identity, and canonicalization uses the actual ∃⊤ merge. -/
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

noncomputable def openUnderBinder {n p : M} (hp : (ℒₒᵣ).IsSemisentence (n+1) p) :
    Bootstrapping.Semiformula M ℒₒᵣ 1 :=
  ⟨subst ℒₒᵣ (qVec ℒₒᵣ (fvarVec n)) p,by
    simpa using hp.isSemiformula.subst (isSemitermVec_fvarVec n 0).qVec⟩

theorem openUnderBinder_free {n p : M} (hp : (ℒₒᵣ).IsSemisentence (n+1) p) :
    (openUnderBinder hp).free = openedNative hp.isSemiformula := by
  apply Bootstrapping.Semiformula.ext
  exact free_subst_qVec_fvarVec hp

theorem NativeOpenIff.bind {n p q : M} (h : NativeOpenIff (n+1) p q)
    (hp : (ℒₒᵣ).IsSemisentence (n+1) p) (hq : (ℒₒᵣ).IsSemisentence (n+1) q) (b : M) :
    NativeOpenIff n (if b=0 then ^∃ p else ^∀ p) (if b=0 then ^∃ q else ^∀ q) := by
  rw [nativeOpenIff_typed hp.isSemiformula hq.isSemiformula,
    ←openUnderBinder_free hp,←openUnderBinder_free hq] at h
  have h' := tprovable_iff_provable.mp (tprovable_mergeTyped_quant_congr b h)
  unfold NativeOpenIff
  by_cases hb : b=0
  · rw [ite_eq_left hb,ite_eq_left hb,substs_ex hp.isSemiformula.isUFormula,substs_ex hq.isSemiformula.isUFormula]
    rw [mergeTypedQuant,mergeTypedQuant,ite_eq_left hb,ite_eq_left hb] at h'
    exact h'
  · rw [ite_eq_right hb,ite_eq_right hb,substs_all hp.isSemiformula.isUFormula,substs_all hq.isSemiformula.isUFormula]
    rw [mergeTypedQuant,mergeTypedQuant,ite_eq_right hb,ite_eq_right hb] at h'
    exact h'

theorem NativeOpenIff.negated {n p q : M} (h : NativeOpenIff n p q)
    (hp : IsSemiformula ℒₒᵣ n p) (hq : IsSemiformula ℒₒᵣ n q) :
    NativeOpenIff n (neg ℒₒᵣ p) (neg ℒₒᵣ q) := by
  rw [nativeOpenIff_typed hp hq] at h
  have h' : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ ∼(openedNative hp) 🡘 ∼(openedNative hq) := by
    generalize openedNative hp = P at h ⊢
    generalize openedNative hq = Q at h ⊢
    cl_prover [h]
  unfold NativeOpenIff
  rw [substs_neg hp (isSemitermVec_fvarVec n 0),substs_neg hq (isSemitermVec_fvarVec n 0)]
  exact tprovable_iff_provable.mp h'

theorem viewCode_dual_neg {n a : M} (ha : View n a) :
    viewCode (dual a) = neg ℒₒᵣ (viewCode a) := by
  simp only [viewCode,dual,dualData,pi₁_pair,pi₂_pair]
  exact flip_wrap_is_neg ha.2.2

theorem NativeOpenIff.piMerge {n a b : M} (d : Bool) (ha : View n a) (hb : View n b) :
    NativeOpenIff n (frontierBoolCode d (viewCode a) (viewCode b)) (viewCode (piJoin d n a b)) := by
  have hl := viewCode_wellFormed ha
  have hr := viewCode_wellFormed hb
  have hj := sigJoin_view (!d) (dual_view ha) (dual_view hb)
  have h := NativeOpenIff.sigmaMerge (!d) (dual_view ha) (dual_view hb)
  rw [viewCode_dual_neg ha,viewCode_dual_neg hb] at h
  have hh := h.negated (frontierBoolCode_typed (!d) hl.neg hr.neg) (viewCode_wellFormed hj)
  rw [piJoin,viewCode_dual_neg hj]
  cases d
  · simpa [frontierBoolCode,neg_and hl.neg.isUFormula hr.neg.isUFormula,
      hl.isUFormula.neg_neg,hr.isUFormula.neg_neg] using hh
  · simpa [frontierBoolCode,neg_or hl.neg.isUFormula hr.neg.isUFormula,
      hl.isUFormula.neg_neg,hr.isUFormula.neg_neg] using hh

theorem NativeOpenIff.canonize {n a : M} (ha : View n a) :
    NativeOpenIff n (viewCode a) (viewCode (canon n a)) := by
  let x := ⟪dummy M,(^⊤:M)⟫
  have hx : View n x := by simp [View,x,dummy]
  have hφ := viewCode_wellFormed ha
  have hψ := viewCode_wellFormed hx
  have hX : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ openedNative hψ := by
    have h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
        (⊤ : Formula M ℒₒᵣ) 🡒 openedNative hψ := by
      apply tprovable_iff_provable.mpr
      have h₀ := provable_vacuous_exs_open_intro (M:=M) (p:=^⊤) (by simp) 1
      rw [show (1:M)=0+1 by simp,qqExss_succ,qqExss_zero] at h₀
      simpa [openedNative,x,viewCode,dummy] using h₀
    exact h ⨀ (by simp)
  have hA : NativeOpenIff n (viewCode a) (frontierBoolCode true (viewCode x) (viewCode a)) := by
    rw [nativeOpenIff_typed hφ (frontierBoolCode_typed true hψ hφ),openedNative_boolean true hψ hφ]
    generalize openedNative hψ = X at hX ⊢
    generalize openedNative hφ = A
    simp only [mergeTypedBool,ite_true]
    cl_prover [hX]
  have hB := hA.chain (NativeOpenIff.sigmaMerge true hx ha) hφ (frontierBoolCode_typed true hψ hφ)
    (viewCode_wellFormed (sigJoin_view true hx ha))
  simpa only [sigJoin,x,pi₁_pair,pi₂_pair,canon,canonData] using hB

theorem NativeOpenIff.dualCanonize {n a : M} (ha : View n a) :
    NativeOpenIff n (viewCode a) (viewCode (dual (canon n (dual a)))) := by
  have hD := dual_view ha
  have hC := canon_view hD
  have h := (NativeOpenIff.canonize hD).negated (viewCode_wellFormed hD) (viewCode_wellFormed hC)
  rw [viewCode_dual_neg ha,(viewCode_wellFormed ha).isUFormula.neg_neg,←viewCode_dual_neg hC] at h
  exact h

end TruthLib.RigidityArithmeticUpper.SatBlock
