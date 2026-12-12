import TruthLib.RigidityArithmeticUpperSatSourcePoint
import TruthLib.PAInductionTruth

/-! The actual Foundation PA checker accepts the actual induction
axiom of every source-internal closed one-place old arithmetic
semiformula, not just standard codes. This lets genuine Cut satisfaction
read that axiom when its relative base includes native PA. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem successor_arg_closed :
    (ℒₒᵣ).IsClosedSemiterm (1:M) (qqAdd (^#0 : M) (numeral 1)) := by
  have h0 : IsSemiterm ℒₒᵣ (1:M) (^#0) := by simp
  have h1 : IsSemiterm ℒₒᵣ (1:M) (numeral 1) := numeral_semiterm _ _
  refine .of_termShift_eq (by simp [qqAdd,h0]) ?_
  have hv : IsUTermVec ℒₒᵣ (2:M) (?[ (^#0 : M), numeral 1]) :=
    (IsSemitermVec.doubleton.mpr ⟨h0,h1⟩).isUTerm
  unfold qqAdd
  rw [termShift_func (by simp) hv,
    termShiftVec_cons₂ h0.isUTerm (numeral_uterm 1),termShift_bvar,numeral_shift]

noncomputable def nativeIndStep (p : M) : M := substs1 ℒₒᵣ (qqAdd (^#0) (numeral 1)) p
noncomputable def nativeIndSeed (p : M) : M := substs1 ℒₒᵣ (numeral 0) p

private theorem nativeIndSubst_closed {m p t : M} (h : (ℒₒᵣ).IsSemisentence 1 p)
    (ht : (ℒₒᵣ).IsClosedSemiterm m t) : (ℒₒᵣ).IsSemisentence m (substs1 ℒₒᵣ t p) := by
  have hW : IsSemitermVec ℒₒᵣ (1 : M) m (t ∷ 0) := by simp [ht.isSemiterm]
  apply h.subst hW
  rw [termShiftVec_cons₁ ht.isSemiterm.isUTerm,ht.termShift_eq]

theorem nativeIndSeed_closed {p : M} (h : (ℒₒᵣ).IsSemisentence 1 p) :
    (ℒₒᵣ).IsSentence (nativeIndSeed p) :=
  nativeIndSubst_closed h (.numeral _ _)

theorem nativeIndStep_closed {p : M} (h : (ℒₒᵣ).IsSemisentence 1 p) :
    (ℒₒᵣ).IsSemisentence 1 (nativeIndStep p) :=
  nativeIndSubst_closed h successor_arg_closed

theorem nativeRelIndBody_eq (p : M) :
    indBodyVal p =
      imp ℒₒᵣ (nativeIndSeed p)
        (imp ℒₒᵣ (^∀ (imp ℒₒᵣ p (nativeIndStep p))) (^∀ p)) :=
  PAInductionTruth.indBodyVal_eq p

theorem nativeRelIndBody_closed {p : M} (hp : (ℒₒᵣ).IsSemisentence 1 p) :
    (ℒₒᵣ).IsSentence (indBodyVal p) := by
  rw [nativeRelIndBody_eq]
  have hz := nativeIndSeed_closed hp
  have hs := nativeIndStep_closed hp
  have hI := Language.IsSemisentence.imp_iff.mpr ⟨hp,hs⟩
  have hQ : (ℒₒᵣ).IsSentence (^∀ (imp ℒₒᵣ p (nativeIndStep p))) :=
    Language.IsSemisentence.all_iff.mpr (by simpa only [zero_add] using hI)
  have hT : (ℒₒᵣ).IsSentence (^∀ p) :=
    Language.IsSemisentence.all_iff.mpr (by simpa only [zero_add] using hp)
  exact Language.IsSemisentence.imp_iff.mpr ⟨hz,Language.IsSemisentence.imp_iff.mpr ⟨hQ,hT⟩⟩

theorem nativeRelIndBody_memPA {p : M} (hp : (ℒₒᵣ).IsSemisentence 1 p) :
    indBodyVal p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class := by
  let b := indBodyVal p
  have h := nativeRelIndBody_closed hp
  apply Peano.mem_Δ₁Class_iff.mpr
  right
  refine ⟨0,Arithmetic.zero_le _,b,le_rfl,by simp [b],h.isSemiformula.isUFormula,h.shift_eq,?_,p,?_,
    hp.isSemiformula,trivial,?_⟩
  · exact le_antisymm h.isSemiformula.bv_le (Arithmetic.zero_le _)
  · rw [subst_eq_self h.isSemiformula (isSemitermVec_fvarVec 0 0)]
    · exact le_indBodyVal _
    · intro i hi; simp at hi
  · rw [subst_eq_self h.isSemiformula (isSemitermVec_fvarVec 0 0)]
    intro i hi; simp at hi

variable (U : Theory CutLanguage.L) [U.Δ₁] [𝗘𝗤 CutLanguage.L ⪯ U]
variable (ax : ∀ p : M, p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class → p ∈ U.Δ₁Class)
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hU : ∀ q ∈ U.Δ₁Class (V := M), CutLanguage.L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → CutLanguage.L.IsSentence q)
variable (h0 : RelativeConsistent (M := M) U (fun p : M => oracle.Evalb ![p]))
local notation "S" => RelativeHenkinSatisfies U ι hι ind oracle

include ax hU hA h0 in
theorem relative_native_indBody_true {p : M} (h : (ℒₒᵣ).IsSemisentence 1 p) :
    S (indBodyVal p) 0 0 := by
  have ha := ax _ (nativeRelIndBody_memPA h)
  have hh := relativeHenkinSet_of_internal_proof U ι hι ind oracle hU hA h0
    (p := ⟨indBodyVal p,(hU _ ha).isSemiformula⟩) (by exact ⟨TProof.byAxm ha⟩)
  exact (relativeHenkinSatisfies_zero_iff U ι hι ind oracle (hU _ ha).isSemiformula 0).mpr hh

end TruthLib.RigidityArithmeticUpper.SatBlock
