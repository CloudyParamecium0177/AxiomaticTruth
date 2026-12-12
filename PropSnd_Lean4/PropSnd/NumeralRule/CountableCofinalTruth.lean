import PropSnd.NumeralRule.CountableCofinalTables
import PropSnd.NumeralRule.PositiveHistoryInduction
import PropSnd.NumeralRule.WitnessVectorConflict
import PropSnd.NumeralRule.DirectedSignedClauses
import PropSnd.NumeralRule.PositiveHistoryFullInduction

/-! A single typed predicate assembled from externally cofinal, internally
coded witness tables. The endpoint here is bounded induction, agreement on
signed decisions, and existence of numeral witnesses. It is not yet the
complete compositionality and regularity theorem. -/
namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem entry_monotone (K : ℕ → V)
    (h : ∀ n, len (K n) ≤ len (K (n+1)) ∧
      ∀ i < len (K n), nth (K (n+1)) i = nth (K n) i)
    {m n : ℕ} (hmn : m ≤ n) {p : V} (hp : hasEntry (K m) p) :
    hasEntry (K n) p := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
    simpa only [hm] using hp
  | succ n ih =>
    rcases lt_or_eq_of_le hmn with hlt | he
    · obtain ⟨i,hi,hei⟩ := ih (Nat.le_of_lt_succ hlt)
      exact ⟨i,hi.trans_le (h n).1,(h n).2 i hi |>.trans hei⟩
    · simpa only [he] using hp

private theorem consistent_union (K : ℕ → V) (out : V) (hout : Sent out)
    (hkeep : ∀ n, len (K n) ≤ len (K (n+1)) ∧
      ∀ i < len (K n), nth (K (n+1)) i = nth (K n) i)
    (hCons : ∀ n, ¬ Level VBase 0 (K n) out) (p : V)
    (hp : ∃ n, hasEntry (K n) p) (hn : ∃ n, hasEntry (K n) (neg p)) : False := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hn
  have ep := entry_monotone K hkeep (le_max_left i j) hi
  have en := entry_monotone K hkeep (le_max_right i j) hj
  exact hCons (max i j) ⟨hout, vector_base_of_complementary_entries ep en⟩

/-- The exact finite choices suffice to construct a typed predicate with a
coded restriction to every bounded interval, preserving the initial list.
Every positive existential gets a literal numeral witness in the same
predicate. This assumes initial consistency at all standard ranks. -/
theorem cofinalTruth_clauses_actual {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    (big out k₀ : V) (hbig : CountableWitness.Nonstandard big) (hout : Sent out)
    (hk₀ : ∀ i < len k₀, Sent (nth k₀ i))
    (h₀ : ∀ j : ℕ, ¬ Level VBase j k₀ out)
    (bounds : ℕ → V) (hcof : ∀ b, ∃ n, b ≤ bounds n) :
    ∃ S : V → Prop, Clauses S ∧ (∀ p, S p → Sent p) ∧ ThetaInduction S ∧
      OrdinaryImpClosed S ∧ (∀ B : V, ∃ v, ∀ e ≤ B, S e ↔ nth v e = 1) ∧
      (∀ p, hasEntry k₀ p → S p) ∧
      (∀ p, Sent p → (S (neg p) ↔ ¬ S p)) ∧
      ∀ x q, S (exQ x q) → ∃ a, S (replace x (num a) q) := by
  obtain ⟨K,v,hzero,hgood,hstep⟩ :=
    cofinalTables_actual cl ind big out k₀ hbig hout hk₀ h₀ bounds
  let S : V → Prop := fun p => ∃ n, hasEntry (K n) p
  have typed : ∀ p, S p → Sent p := by
    rintro p ⟨n,i,hi,rfl⟩
    exact (hgood n).1 i hi
  have noBoth (p : V) : S p → S (neg p) → False :=
    consistent_union K out hout (fun n => (hstep n).2.2)
      (fun n => (hgood n).2 0) p
  have bit_exact (n : ℕ) (p : V) (hp : p ≤ bounds n) (hs : Sent p) :
      S p ↔ bit (v n) p = 1 := by
    have h := update_contains_sign (K n) (bounds n) (v n) p hp hs
    have hEntry : S (if bit (v n) p = 1 then p else neg p) :=
      ⟨n+1,(hstep n).2.1.symm ▸ h⟩
    by_cases hb : bit (v n) p = 1
    · rw [if_pos hb] at hEntry
      exact ⟨fun _ => hb,fun _ => hEntry⟩
    · rw [if_neg hb] at hEntry
      exact ⟨fun x => (noBoth p x hEntry).elim,fun x => (hb x).elim⟩
  have signDec (p : V) (hp : Sent p) : S p ∨ S (neg p) := by
    obtain ⟨n,hb⟩ := hcof p
    have he := update_contains_sign (K n) (bounds n) (v n) p hb hp
    split at he
    · exact Or.inl ⟨n+1,(hstep n).2.1.symm ▸ he⟩
    · exact Or.inr ⟨n+1,(hstep n).2.1.symm ▸ he⟩
  have hWitness (x q : V) (h : S (exQ x q)) : ∃ a, S (replace x (num a) q) := by
    let p := exQ x q
    have hs := typed p h
    obtain ⟨n,hb⟩ := hcof p
    have hbit := (bit_exact n p hb hs).mp h
    have he := update_contains_witness (K n) (bounds n) (v n) p x q hb hs rfl hbit
    exact ⟨_,n+1,(hstep n).2.1.symm ▸ he⟩
  have hdir : DirectedEntries K := by
    intro i j
    exact ⟨max i j,fun p h => h.elim
      (entry_monotone K (fun n => (hstep n).2.2) (le_max_left i j))
      (entry_monotone K (fun n => (hstep n).2.2) (le_max_right i j))⟩
  have clauses : Clauses S := signedUnion_clauses K
    (fun n => (hgood n).1) hdir hout (fun n => (hgood n).2 0) signDec hWitness
  have tabs : ∀ B : V, ∃ v, ∀ e ≤ B, S e ↔ nth v e = 1 := by
    apply PositiveHistory.merged_bounded_entries (U := fun _ => False)
    · intro B
      exact ⟨0, by intro e he; simp⟩
    · intro p hn
      exact ⟨fun h => hn (typed p h), False.elim⟩
    · intro B
      obtain ⟨n,hn⟩ := hcof B
      exact ⟨v n,fun p hp hs => bit_exact n p (hp.trans hn) hs⟩
  have sound : OrdinaryImpClosed S :=
    signedUnion_impClosed K (fun n => (hgood n).1) hdir hout (fun n => (hgood n).2 0) signDec
  refine ⟨S,clauses,typed,PositiveHistory.theta_of_bounded_entries tabs,sound,tabs,?_,?_,hWitness⟩
  · intro p hp
    exact ⟨0,hzero.symm ▸ hp⟩
  · intro p hp
    exact ⟨fun hn h => noBoth p h hn,fun hn => (signDec p hp).resolve_left hn⟩

theorem cofinalTruth_actual {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    (big out k₀ : V) (hbig : CountableWitness.Nonstandard big) (hout : Sent out)
    (hk₀ : ∀ i < len k₀, Sent (nth k₀ i))
    (h₀ : ∀ j : ℕ, ¬ Level VBase j k₀ out)
    (bounds : ℕ → V) (hcof : ∀ b, ∃ n, b ≤ bounds n) :
    ∃ S : V → Prop, (∀ p, S p → Sent p) ∧ ThetaInduction S ∧
      (∀ p, hasEntry k₀ p → S p) ∧
      (∀ p, Sent p → (S (neg p) ↔ ¬ S p)) ∧
      ∀ x q, S (exQ x q) → ∃ a, S (replace x (num a) q) := by
  obtain ⟨S,_,ht,hθ,_,_,hk,hn,hw⟩ :=
    cofinalTruth_clauses_actual cl ind big out k₀ hbig hout hk₀ h₀ bounds hcof
  exact ⟨S,ht,hθ,hk,hn,hw⟩

end PropSnd.NumeralRule.WitnessTable
