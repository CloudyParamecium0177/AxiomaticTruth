import PropSnd.Reflection.NamedNativeTruthChartReadout
import PropSnd.Reflection.NamedNativeTruthClosed
import PropSnd.Reflection.NamedNativeTruthTree

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.Hilbert
open PropSnd.NumeralRule.NamedEncode
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1800000

private theorem chartChild_binary_choice (p i : V) :
    chartChild p i = chartChild p (if i=0 then 0 else 1) := by
  by_cases h : i=0
  · simp [h]
  · simp [chartChild,h]

/-- For every internal named code, arithmetic chart enumeration reduces
each quantified step to an actual fresh name, and truth induction reads
the finitely enumerated proof tree in reverse order. This does not invoke
REG, ambient induction for a truth-language formula with unbounded
quantifiers, or restrictions to standard input syntax. -/
theorem namedNativeAt_all {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T) (p : V) :
    NamedNativeAt T p := by
  let K := logicCount p
  let L := Exp.exp (K+1)
  let N := L-1
  let s := chartHeap p L
  have hL₂ : (2:V) ≤ L := by
    unfold L
    rw [exp_succ]
    calc
      (2:V) = 2*1 := (mul_one _).symm
      _ ≤ 2*Exp.exp K :=
        mul_le_mul_of_nonneg_left (pos_iff_one_le.mp (exp_pos K)) (zero_le _)
  have hL₁ : (1:V) < L := (by simp : (1:V)<2).trans_le hL₂
  have hN : N+1 = L := tsub_add_cancel_of_le hL₁.le
  have hNlt : N < L := by rw [← hN]; exact lt_add_one _
  have hNpos : (0:V) < N := by
    by_contra H
    have he : N=0 := le_antisymm (le_of_not_gt H) (zero_le _)
    rw [he,zero_add] at hN
    exact hL₁.ne hN
  let f (i : V) := namedNativeChartRow (nth s (N-i))
  haveI : Language.DefinableFunction₁ ℒₒᵣ f := by
    unfold f
    arith_def
  have steps (i : V) (hi : i<N) (ih : ∀ u<i, T (f u)) : T (f i) := by
    let j := N-i
    have hj0 : 0 < j := tsub_pos_of_lt hi
    have hjN : j≤N := tsub_le_self
    have hjL : j<L := hjN.trans_lt hNlt
    let q := nth s j
    change T (namedNativeChartRow q)
    apply (namedNativeChartRow_truth cl ind q).mpr
    apply namedNativeAt_children cl ind q
    intro b hb
    let c : V := if b=0 then 0 else 1
    have hc : c < 2 := by unfold c; split <;> simp
    let k := j*2+c
    have hjk : j < k := by
      have hh : j < j*2 := by simpa [mul_two] using lt_add_of_pos_right j hj0
      exact hh.trans_le le_self_add
    have hlevel : j < Exp.exp K := by
      by_contra H
      have hh := chartHeap_rank_tail p L K le_rfl j hjL (le_of_not_gt H)
      change logicCount q+K ≤ K at hh
      have hz : logicCount q ≤ 0 := le_of_add_le_add_right (by simpa using hh : logicCount q+K ≤ 0+K)
      exact (not_lt_of_ge hz) hb
    have hkL : k < L := by
      unfold k L
      rw [exp_succ,mul_comm (2:V) (Exp.exp K)]
      have hk : j*2+c < (j+1)*2 := by
        rw [add_mul,one_mul]
        exact add_lt_add_left hc _
      exact hk.trans_le (mul_le_mul_of_nonneg_right (lt_iff_succ_le.mp hlevel) (by simp))
    have hkN : k≤N := lt_succ_iff_le.mp (by rwa [← hN] at hkL)
    have hi' : N-k < i := by
      by_contra H
      have hh := tsub_le_tsub_left (le_of_not_gt H) N
      rw [tsub_tsub_cancel_of_le hkN] at hh
      exact hjk.not_ge hh
    have hread := (namedNativeChartRow_truth cl ind (nth s k)).mp
      (show T (namedNativeChartRow (nth s k)) by
        have H := ih (N-k) hi'
        dsimp only [f] at H
        rwa [tsub_tsub_cancel_of_le hkN] at H)
    change NamedNativeAt T (chartChild q b)
    rw [chartChild_binary_choice]
    change NamedNativeAt T (chartChild q c)
    exact (chartHeap_child (pos_iff_one_le.mp hj0) hc hkL) ▸ hread
  have H := definable_truth_trace ind f N steps (N-1) (tsub_lt_self hNpos (by simp))
  dsimp only [f] at H
  rw [tsub_tsub_cancel_of_le (pos_iff_one_le.mp hNpos), chartHeap_root _ _ hL₁] at H
  exact (namedNativeChartRow_truth cl ind p).mp H

open private dx_closed from PropSnd.Reflection.GlobalNamedFixedChart
/-- On an actual closed input and a legal closed decoded output, the
agreement is literally preservation of the original truth predicate. -/
theorem named_native_roundtrip_truth {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    {p : V} (h : Sent p) :
    T (foundationEnvFormula 0 (encodeFormula p)) ↔ T p := by
  have H := namedNativeAt_all cl ind p (0:V) (0:V) (fun _ => by simp)
  rw [dx_closed (named_native_roundtrip_sent h),dx_closed h] at H
  exact H

end PropSnd.Reflection
