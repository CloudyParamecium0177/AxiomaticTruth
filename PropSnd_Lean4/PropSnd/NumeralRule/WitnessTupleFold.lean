import PropSnd.NumeralRule.WitnessTupleAssembler
import PropSnd.NumeralRule.WitnessRoster

namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1600000

noncomputable abbrev tupleZero (t : V) : V := eqn (variableTerm t) 0

noncomputable def tupleFoldStep (t u y p s : V) : V :=
  ⟪tuplePrepend t u y p (π₂ s), tuplePrepend u t y p (π₁ s)⟫

/-- A reverse traversal table whose state contains both syntactically
separate versions of the same suffix, using alternating guide names. -/
def TupleFold (r t u y n s : V) : Prop :=
  len s = n+1 ∧ nth s 0 = ⟪tupleZero t,tupleZero u⟫ ∧
    ∀ j < n, nth s (j+1) = tupleFoldStep t u y (nth r (len r-(j+1))) (nth s j)

theorem tupleFold_ex (r t u y : V) : ∀ n, ∃ s, TupleFold r t u y n s := by
  apply paInd
  · unfold TupleFold tupleFoldStep tuplePrepend tupleZero
    generalize prependGraph t y u = c₁
    generalize prependGraph u y t = c₂
    unfold exQ
    arith_def
  · refine ⟨concat 0 ⟪tupleZero t,tupleZero u⟫,by simp [TupleFold]⟩
  · intro n hn
    obtain ⟨s,hs,h0,hr⟩ := hn
    let p := nth r (len r-(n+1))
    let a := tupleFoldStep t u y p (nth s n)
    let next := concat s a
    have same (j : V) (hj : j < n+1) : nth next j = nth s j :=
      concat_nth_lt _ _ (hs ▸ hj)
    refine ⟨next,by simp [next,hs],by rw [same 0 (by simp),h0],?_⟩
    intro j hj
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with h | he
    · rw [same _ (add_lt_add_right h 1),same _ (h.trans (lt_add_one _)),hr _ h]
    · subst j
      rw [same _ (lt_add_one _)]
      exact concat_nth_len' s a hs

theorem tupleFold_scope {r t u y n s : V} (h : TupleFold r t u y n s)
    (hr : ∀ i < len r, Sent (nth r i) ∧ (exTagP .arg).eval (nth r i) = 1)
    (hn : n ≤ len r) :
    ∀ j ≤ n, Only t (π₁ (nth s j)) ∧ Only u (π₂ (nth s j)) := by
  apply paInd
  · unfold Only
    arith_def
  · intro _
    rw [h.2.1,pi₁_pair,pi₂_pair]
    exact ⟨fun x a hx => by simp [Ne.symm hx],fun x a hx => by simp [Ne.symm hx]⟩
  · intro j ih hj
    have hlt : j < n := lt_of_lt_of_le (lt_add_one j) hj
    have hpos : 0 < len r := (zero_le j).trans_lt (hlt.trans_le hn)
    have hp := hr _ (tsub_lt_self hpos ((zero_le j).trans_lt (lt_add_one j)))
    obtain ⟨ht,hu⟩ := ih hlt.le
    rw [h.2.2 j hlt]
    change Only t (π₁ (tupleFoldStep t u y _ _)) ∧ Only u (π₂ (tupleFoldStep t u y _ _))
    simpa only [tupleFoldStep,pi₁_pair,pi₂_pair] using And.intro
      (tuplePrepend_only (t:=t) (y:=y) hp.1 hp.2 hu)
      (tuplePrepend_only (t:=u) (y:=y) hp.1 hp.2 ht)

end PropSnd.NumeralRule.WitnessTable
