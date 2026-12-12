import PropSnd.NumeralRule.PositiveHistoryRhoCovered
import PropSnd.NumeralRule.CountableCofinalRegularity

/-! Realize the odd seed by the actual same-domain cofinal construction.
The remaining proof obligations are the exact arithmetic-cutoff source
and standard-rank consistency for that literal seed. -/
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Arithmetic.Code
open PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open PropSnd.NumeralRule.CountableWitness PropSnd.NumeralRule.WitnessTable
open PropSnd.NumeralRule.WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

noncomputable def markedSeed (p z : V) : V :=
  concat (vectorPrefixTheory p z) (vectorSigma p z 1)

theorem markedSeed_entries (p z : V) :
    hasEntry (markedSeed p z) (signedPrefix p z) ∧
    hasEntry (markedSeed p z) (vectorSigma p z 1) := by
  have hP : vectorPrefixTheory p z = concat 0 (signedPrefix p z) :=
    vectorPrefixTheoryP_exact p z
  constructor
  · have hs : (0:V) < len (vectorPrefixTheory p z) := by simp [hP]
    have ht : (0:V) < len (markedSeed p z) := by simp [markedSeed,hP]
    refine ⟨0,ht,?_⟩
    rw [markedSeed,concat_nth_lt _ _ hs,hP]
    simp
  · refine ⟨len (vectorPrefixTheory p z),by simp [markedSeed],?_⟩
    exact concat_nth_len _ _

open private vectorPrefix_nth from PropSnd.NumeralRule.PositiveHistoryVectorParity

theorem markedSeed_sent (p z : V) :
    ∀ i < len (markedSeed p z), Sent (nth (markedSeed p z) i) := by
  intro i hi
  unfold markedSeed at hi ⊢
  rw [len_concat] at hi
  rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with h | rfl
  · rw [concat_nth_lt _ _ h,vectorPrefix_nth p z i h]
    exact signedPrefix_sent z p
  · rw [concat_nth_len]
    exact vectorSigma_sent _ _ _

/-- Odd activation is realized on the same countable arithmetic model.
Retaining the literal prefix makes this the new model's own unique
canonical sign table, independently of the source truth used for choice. -/
theorem countable_odd_source_of_standardConsistency [Countable V] {T : V → Prop}
    (ct : (expanded T).toStruc ⊧* CT0) (p z : V) (hp : Nonstandard p)
    (canonical : CanonicalSignTable p z)
    (hcons : ∀ j : ℕ, ¬ Level VBase j (markedSeed p z) (Code.neg (Code.eqn 0 0))) :
    ∃ U : V → Prop, (expanded U).toStruc ⊧* CT0 ∧ Simul.Reg U ∧
      (CanonicalSignTable p z ∧ U (signedPrefix p z)) ∧
      (∀ y, CanonicalSignTable p y ∧ U (signedPrefix p y) → y = z) ∧
      U (vectorSigma p z 1) := by
  have cl := extractClauses T (ct.models_set (Cbase_sub_CT0 (Or.inr rfl)))
  have θ := theta_of_bounded_entries (raw_bounded_truth_table_CT0 ct)
  obtain ⟨U,full,keep⟩ := countableModel_CT0REG cl θ p (Code.neg (Code.eqn 0 0))
    (markedSeed p z) hp (sentNeg _ sentZeroEq) (markedSeed_sent p z) hcons
  have ctU : (expanded U).toStruc ⊧* CT0 := by
    letI expV := expanded U
    change V ⊧ₘ* CT0
    exact (ModelsTheory.add_iff.mp full).1
  have regU : Simul.Reg U :=
    models_regSentence.mp (full.models_set (Or.inr (Set.mem_singleton _)))
  have clU := extractClauses U (ctU.models_set (Cbase_sub_CT0 (Or.inr rfl)))
  have θU := theta_of_bounded_entries (raw_bounded_truth_table_CT0 ctU)
  have indU : (expanded U).toStruc ⊧ inductionSentenceRaw sourceCodingB :=
    ctU.models_set (Or.inr ⟨⟨3,sourceCodingB⟩,rfl⟩)
  have choice : CanonicalSignTable p z ∧ U (signedPrefix p z) :=
    ⟨canonical,keep _ (markedSeed_entries p z).1⟩
  obtain ⟨q,_,unique⟩ := unique_true_signedPrefix clU θU indU p
  exact ⟨U,ctU,regU,choice,fun y hy => (unique y hy).trans (unique z choice).symm,
    keep _ (markedSeed_entries p z).2⟩

#print axioms markedSeed_entries
#print axioms markedSeed_sent
#print axioms countable_odd_source_of_standardConsistency

end PropSnd.NumeralRule.PositiveHistory
