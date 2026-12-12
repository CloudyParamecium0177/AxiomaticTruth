import PropSnd.NumeralRule.HistoryTableReadout

/-! The paper's induction bridge from cofinally available literal sign
tables. Truth need not be arithmetically definable and the tables need
not be uniformly definable or indexed by an internal cofinal sequence. -/
namespace PropSnd.NumeralRule.PositiveHistory
set_option maxHeartbeats 2000000
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Reflection
open Code
open WitnessTable
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem theta_of_bounded_entries {S : V → Prop}
    (tables : ∀ B : V, ∃ v, ∀ e ≤ B, S e ↔ nth v e = 1) :
    ThetaInduction S := by
  intro c d m B hzero hstep k
  obtain ⟨v,hv⟩ := tables B
  have equiv (x : V) :
      thetaB.holdsRaw S (adjoin x (thetaParams c d m B)) ↔
        ∀ i < x, i < m → ∀ e < B+1, Entry c d i e → nth v e = 1 := by
    rw [thetaB_holds]
    simp only [lt_succ_iff_le]
    constructor
    · intro h i hi hm e he hc
      exact (hv e he).mp (h i hi hm e he hc)
    · intro h i hi hm e he hc
      exact (hv e he).mpr (h i hi hm e he hc)
  refine (equiv k).mpr ?_
  have arith : ∀ x : V, ∀ i < x, i < m → ∀ e < B+1, Entry c d i e → nth v e = 1 := by
    apply paInd
    · unfold Entry
      arith_def
    · exact (equiv 0).mp hzero
    · intro n ih
      exact (equiv (n+1)).mp (hstep n ((equiv n).mpr ih))
  exact arith k

/-- Literally combine available source values off sentences with the
rebuilt sentence values, without assuming the new predicate is typed. -/
theorem theta_with_unchanged_other {S U : V → Prop}
    (stable : ∀ e, ¬ Sent e → (S e ↔ U e))
    (source : ∀ B : V, ∃ v, ∀ e ≤ B, U e ↔ nth v e = 1)
    (signs : ∀ B : V, ∃ v, ∀ e ≤ B, Sent e → (S e ↔ bit v e = 1)) :
    ThetaInduction S := by
  classical
  apply theta_of_bounded_entries
  intro B
  obtain ⟨a,ha⟩ := signs B
  obtain ⟨c,hc⟩ := source B
  let comp : Program := .condEq (.call Program.sentenceTest Program.k) .one
    (.call (signBit (.fst .arg) (.snd .arg)) (.pair (.fst Program.par) Program.k)) (.entry (.snd Program.par) Program.k)
  let v := Program.tab comp (B+1) ⟪π₁ a,c⟫
  refine ⟨v, fun e he => ?_⟩
  have hf : nth v e = if Sent e then bit a e else nth c e := by
    unfold v
    rw [Program.tab_entry _ _ _ _ (lt_succ_iff_le.mpr he)]
    simp only [comp, Program.eval_condEq, Program.eval_call, Program.k, Program.par,
      Program.eval_fst, Program.eval_snd, Program.eval_arg, pi₁_pair, pi₂_pair,
      Program.eval_one, Program.sentencePass, Program.eval_entry, Program.eval_pair, bit]
  rw [hf]
  by_cases h : Sent e
  · simpa [h] using ha e he h
  · simpa [h] using (stable e h).trans (hc e he)

end PropSnd.NumeralRule.PositiveHistory
