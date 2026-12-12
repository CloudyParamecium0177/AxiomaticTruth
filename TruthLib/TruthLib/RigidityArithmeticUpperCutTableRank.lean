import TruthLib.RigidityArithmeticUpperCutTablePredecessors
import TruthLib.RigidityArithmeticUpperSatRankBalance
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open SatBlock
set_option linter.style.haveILetI false
open InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize
set_option maxHeartbeats 700000

/-- Standard bound on the rank, not on arithmetic term length. -/
def LowRank (n p : M) : Prop := ∃ k : ℕ, SigmaPullback (k:M) n p

theorem lowRank_scope {n p c : M} (h : LowRank n p) (hc : ∀ k : ℕ, (k:M) ≤ c) :
    SigmaPullback c n p := by
  obtain ⟨k,hk⟩ := h
  exact ⟨hk.1,hk.2.trans (hc k)⟩

theorem lowRank_bounded {n p : M} (hp : IsSemiformula ℒₒᵣ n p) (hb : IsBounded p) :
    LowRank n p := ⟨0,sigmaPullback_bounded hp hb⟩

theorem lowRank_boolean (d : Bool) {n p q : M} (hp : LowRank n p) (hq : LowRank n q) :
    LowRank n (boolCode d p q) := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  refine ⟨a+b,sigmaPullback_boolean d ⟨ha.1,ha.2.trans ?_⟩ ⟨hb.1,hb.2.trans ?_⟩⟩
  · rw [Nat.cast_add]; simp
  · rw [Nat.cast_add]; simp

private theorem lowRank_blocks (b v : M) :
    blocks (b ∷ v) ≤ blocks v + 1 := by
  rw [blocks_adjoin]
  split
  · exact le_rfl
  · exact le_of_lt (lt_add_one _)

theorem lowRank_all {n p : M} (h : LowRank (n+1) p) :
    LowRank n (^∀ p) := by
  obtain ⟨k,hk⟩ := h
  have hf := IsSemiformula.all.mpr hk.1
  by_cases hb : IsBounded (^∀ p)
  · exact lowRank_bounded hf hb
  refine ⟨k+1+1+1,hf,?_⟩
  rw [compile_all hk.1.isUFormula,favorBounded,ite_eq_right hb,Nat.cast_succ,Nat.cast_succ,Nat.cast_succ]
  let t := compile (n+1) p
  change stateSigma (bindPi n t) ≤ _
  rw [bindPi_rank_eq]
  have hs : stateSigma t ≤ (k:M) := hk.2
  have hh : statePi t ≤ (k:M) + 1 := (compile_rank_balance hk.1).2.trans (add_le_add_left hs 1)
  have hu : blocks (π₁ (π₂ t)) ≤ (k:M) + 1 := by
    apply le_trans _ hh
    unfold statePi piRank
    split
    · exact le_rfl
    · exact le_of_lt (lt_add_one _)
  apply add_le_add_left
  have hw := (lowRank_blocks 1 (π₁ (π₂ t))).trans (add_le_add_left hu 1)
  simpa only [statePi,bindPi,prepend,pi₁_pair,pi₂_pair,piRank,nth_adjoin_zero,or_true,ite_true] using hw

theorem lowRank_exs {n p : M} (h : LowRank (n+1) p) :
    LowRank n (^∃ p) := by
  obtain ⟨k,hk⟩ := h
  have hf := IsSemiformula.exs.mpr hk.1
  by_cases hb : IsBounded (^∃ p)
  · exact lowRank_bounded hf hb
  refine ⟨k+1,hf,?_⟩
  rw [compile_exs hk.1.isUFormula,favorBounded,ite_eq_right hb,Nat.cast_succ]
  let t := compile (n+1) p
  have hu : blocks (π₁ (π₁ t)) ≤ (k:M) := by
    apply le_trans _ hk.2
    change blocks (π₁ (π₁ t)) ≤ sigmaRank (π₁ (π₁ t))
    unfold sigmaRank
    split
    · exact le_rfl
    · exact le_of_lt (lt_add_one _)
  have hw := (lowRank_blocks 0 (π₁ (π₁ t))).trans (add_le_add_left hu 1)
  change stateSigma (bindSig n t) ≤ _
  simpa only [stateSigma,bindSig,prepend,pi₁_pair,sigmaRank,nth_adjoin_zero,or_true,ite_true] using hw

end TruthLib.RigidityArithmeticUpper.CutLanguage
