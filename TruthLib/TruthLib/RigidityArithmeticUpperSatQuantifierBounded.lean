import TruthLib.RigidityArithmeticUpperSatUniversal

/-! Bounded-quantifier codes use their literal unbounded constructor
on a guard plus body. Its original child is proved bounded and is
disquoted, rather than substituting a different CS clause. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem bounded_ex_shape {p : M} (h : IsBounded (^∃ p)) :
    ∃ t q, IsUTerm ℒₒᵣ t ∧ IsBounded q ∧ p = ((^#0 : M) ^< termBShift ℒₒᵣ t) ^⋏ q := by
  rcases h.case with h | h | ⟨k,r,v,h⟩ | ⟨k,r,v,h⟩ | ⟨p,q,_,_,h⟩ | ⟨p,q,_,_,h⟩ |
    ⟨u,q,⟨t,ht,rfl⟩,hq,h⟩ | ⟨u,q,⟨t,ht,rfl⟩,hq,h⟩ <;>
    simp_all [qqVerum,qqFalsum,qqRel,qqNRel,qqAnd,qqOr,qqAll,qqExs,qqBall,qqBex]
  exact ⟨t,ht,rfl⟩

theorem bounded_all_shape {p : M} (h : IsBounded (^∀ p)) :
    ∃ t q, IsUTerm ℒₒᵣ t ∧ IsBounded q ∧ p = ((^#0 : M) ^≮ termBShift ℒₒᵣ t) ^⋎ q := by
  rcases h.case with h | h | ⟨k,r,v,h⟩ | ⟨k,r,v,h⟩ | ⟨p,q,_,_,h⟩ | ⟨p,q,_,_,h⟩ |
    ⟨u,q,⟨t,ht,rfl⟩,hq,h⟩ | ⟨u,q,⟨t,ht,rfl⟩,hq,h⟩ <;>
    simp_all [qqVerum,qqFalsum,qqRel,qqNRel,qqAnd,qqOr,qqAll,qqExs,qqBall,qqBex]
  exact ⟨t,ht,rfl⟩

theorem boundedSat_native_ex {p e : M} (h : IsBounded (^∃ p)) :
    IsBounded p ∧ (BoundedSatisfied e (^∃p) ↔ ∃ x : M, BoundedSatisfied (x ∷ e) p) := by
  obtain ⟨t,q,ht,hq,rfl⟩ := bounded_ex_shape h
  refine ⟨by simp [Arithmetic.qqLT,hq],?_⟩
  change BoundedSatisfied e (qqBex (termBShift ℒₒᵣ t) q) ↔ _
  rw [BoundedSatisfied.bex_iff ht]
  apply exists_congr
  intro x
  rw [BoundedSatisfied.and_iff,BoundedSatisfied.lt_iff (by simp) ht.termBShift,
    termVal_bvar,nth_adjoin_zero,termVal_termBShift ht]

theorem boundedSat_native_all {p e : M} (h : IsBounded (^∀ p)) (hu : IsUFormula ℒₒᵣ p) :
    IsBounded p ∧ (BoundedSatisfied e (^∀p) ↔ ∀ x : M, BoundedSatisfied (x ∷ e) p) := by
  obtain ⟨t,q,ht,hq,rfl⟩ := bounded_all_shape h
  refine ⟨by simp [Arithmetic.qqNLT,hq],?_⟩
  obtain ⟨h₀,hq'⟩ := IsUFormula.or.mp hu
  change BoundedSatisfied e (qqBall (termBShift ℒₒᵣ t) q) ↔ _
  rw [BoundedSatisfied.ball_iff ht hq hq']
  apply forall_congr'
  intro x
  rw [BoundedSatisfied.or_iff (by simp [Arithmetic.qqNLT]) h₀ hq hq',
    BoundedSatisfied.nlt_iff (by simp) ht.termBShift,termVal_bvar,nth_adjoin_zero,termVal_termBShift ht]
  exact imp_iff_not_or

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
variable (hDiag : ArithmeticDiagramAccepted (M := M) oracle)
local notation "D" => RelativeDomain U ι hι ind oracle
local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "Pm" => relativeCutPA U ax ι hι ind oracle hU hA h0 hDiag
local notation "Lc" => literalCutSat U ι hι ind oracle

include ax hDiag in
theorem literalCutSat_bounded_exists (a : M) (p e : D) :
    letI := Ar
    letI := Pm
    IsSemiformula ℒₒᵣ (len e+1) p → IsBounded (^∃ p) →
      (Lc a (^∃ p) e ↔ ∃ x : D, Lc a p (x ∷ e)) := by
  letI := Ar
  letI := Pm
  intro hp hb
  obtain ⟨hp',h⟩ := boundedSat_native_ex (e := e) hb
  have hpar : IsSemiformula ℒₒᵣ (len e) (^∃p) := IsSemiformula.exs.mpr hp
  rw [literalCutSat_bounded U ax ι hι ind oracle hU hA h0 hDiag a _ e hpar hb,h]
  apply exists_congr
  intro x
  exact (literalCutSat_bounded U ax ι hι ind oracle hU hA h0 hDiag a p (x ∷ e)
    (by simpa only [len_adjoin] using hp) hp').symm

include ax hDiag in
theorem literalCutSat_bounded_all (a : M) (p e : D) :
    letI := Ar
    letI := Pm
    IsSemiformula ℒₒᵣ (len e+1) p → IsBounded (^∀ p) →
      (Lc a (^∀ p) e ↔ ∀ x : D, Lc a p (x ∷ e)) := by
  letI := Ar
  letI := Pm
  intro hp hb
  obtain ⟨hp',h⟩ := boundedSat_native_all (e := e) hb hp.isUFormula
  have hpar : IsSemiformula ℒₒᵣ (len e) (^∀p) := IsSemiformula.all.mpr hp
  rw [literalCutSat_bounded U ax ι hι ind oracle hU hA h0 hDiag a _ e hpar hb,h]
  apply forall_congr'
  intro x
  exact (literalCutSat_bounded U ax ι hι ind oracle hU hA h0 hDiag a p (x ∷ e)
    (by simpa only [len_adjoin] using hp) hp').symm

end TruthLib.RigidityArithmeticUpper.SatBlock
