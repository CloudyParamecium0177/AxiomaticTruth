import PropSnd.NumeralRule.WitnessTupleCertificates
import PropSnd.NumeralRule.WitnessTablePrefix

/-! A countable sequence of genuine finite choices. The consistency carried
by the sequence is at every externally standard numeral-rule level. -/
namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1200000

open private sent_snoc from PropSnd.NumeralRule.WitnessTupleSignedLegality
open private rowInstance_sent from PropSnd.NumeralRule.WitnessTupleCertificates

theorem update_sent (k v b : V) (hk : ∀ i < len k, Sent (nth k i)) :
    ∀ i < len (updateP.eval ⟪k,⟪b,v⟫⟫), Sent (nth (updateP.eval ⟪k,⟪b,v⟫⟫) i) := by
  classical
  have hWs : ∀ j, ∀ i < len (π₁ (π₂ (scanSteps k v j))),
      Sent (nth (π₁ (π₂ (scanSteps k v j))) i) := by
    apply paInd
    · unfold scanSteps
      arith_def
    · simp
    · intro j ih
      rw [scanSteps_recurrence]
      split
      · rename_i hj
        split
        · split
          · rename_i he
            simp only [pi₁_pair,pi₂_pair]
            exact sent_snoc ih (rowInstance_sent hj he _)
          · simpa only [pi₁_pair,pi₂_pair] using ih
        · simpa only [pi₁_pair,pi₂_pair] using ih
      · exact ih
  let s := scanSteps k v (b+1)
  let l := π₁ s
  let w := π₁ (π₂ s)
  rw [updateP_eval]
  change ∀ i < len (appendPart l w (len w)), Sent (nth (appendPart l w (len w)) i)
  intro i hi
  by_cases h : i < len l
  · rw [appendPart_left _ _ _ _ h]
    exact scan_signed_sent k v hk (b+1) i h
  · have hle : len l ≤ i := le_of_not_gt h
    have he : i = len l + (i - len l) := (add_tsub_cancel_of_le hle).symm
    have hi' : i - len l < len w := by
      rw [len_append,he] at hi
      exact (add_lt_add_iff_left _).mp hi
    rw [he, appendPart_right _ _ _ _ hi']
    exact hWs (b+1) _ hi'

private def GoodList (out k : V) : Prop :=
  (∀ i < len k, Sent (nth k i)) ∧ ∀ n : ℕ, ¬ Level VBase n k out

private def nextTable {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    (big b out : V) (hbig : CountableWitness.Nonstandard big) (hout : Sent out)
    (k : {k : V // GoodList out k}) :
    { v : V // validP.eval ⟪k.val,⟪b,v⟫⟫ = 1 ∧
      GoodList out (updateP.eval ⟪k.val,⟪b,v⟫⟫) } := by
  classical
  apply Classical.choice
  obtain ⟨v,hv,hc⟩ := realizeTable_vector cl ind k.val b out big hbig k.property.1 hout k.property.2
  exact ⟨⟨v,hv,update_sent k.val v b k.property.1,hc⟩⟩

private def cofinalChain {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    (big out : V) (hbig : CountableWitness.Nonstandard big) (hout : Sent out)
    (bounds : ℕ → V) (k₀ : {k : V // GoodList out k}) : ℕ → {k : V // GoodList out k}
  | 0 => k₀
  | n+1 =>
    let k := cofinalChain cl ind big out hbig hout bounds k₀ n
    let v := nextTable cl ind big (bounds n) out hbig hout k
    ⟨updateP.eval ⟪k.val,⟪bounds n,v.val⟫⟫,v.property.2⟩

/-- Along the given bounds the actual paper update retains every initial
premise, keeps every appended entry sentential, and avoids the target at
all standard ranks. The natural-number index is external; all list and
table lengths are internal. -/
theorem cofinalTables_actual {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    (big out k₀ : V) (hbig : CountableWitness.Nonstandard big) (hout : Sent out)
    (hk₀ : ∀ i < len k₀, Sent (nth k₀ i))
    (h₀ : ∀ j : ℕ, ¬ Level VBase j k₀ out) (bounds : ℕ → V) :
    ∃ K tab : ℕ → V, K 0 = k₀ ∧
      (∀ n, (∀ i < len (K n), Sent (nth (K n) i)) ∧
        ∀ j : ℕ, ¬ Level VBase j (K n) out) ∧
      ∀ n, validP.eval ⟪K n,⟪bounds n,tab n⟫⟫ = 1 ∧
        K (n+1) = updateP.eval ⟪K n,⟪bounds n,tab n⟫⟫ ∧
        len (K n) ≤ len (K (n+1)) ∧
        ∀ i < len (K n), nth (K (n+1)) i = nth (K n) i := by
  let κ := cofinalChain cl ind big out hbig hout bounds ⟨k₀,hk₀,h₀⟩
  let ν (n : ℕ) := nextTable cl ind big (bounds n) out hbig hout (κ n)
  refine ⟨fun n => (κ n).val, fun n => (ν n).val, rfl,fun n => (κ n).property,?_⟩
  intro n
  refine ⟨(ν n).property.1,rfl,?_⟩
  exact update_keeps_prefix (κ n).val (bounds n) (ν n).val

end
end PropSnd.NumeralRule.WitnessTable
