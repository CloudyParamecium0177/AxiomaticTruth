import PropSnd.NumeralRule.PositiveHistoryCoverageFromLob

/-! Final countable disagreement assembly for the concrete box majorant.
There is no supplied coverage predicate; the exact rank and cutoff
obligations are retained explicitly. -/
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Arithmetic.Code
open PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open PropSnd.NumeralRule.CountableWitness
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] [Countable V]

theorem countable_rhoBox_disagreement_from_lob {T : V → Prop}
    (ct : (expanded T).toStruc ⊧* CT0) (test : Program)
    (p z : V) (hp : Nonstandard p) (hit : test.eval p = 1) (first : ∀ j < p, test.eval j ≠ 1)
    (chosen : CanonicalSignTable p z ∧ T (signedPrefix p z))
    (oddLob : ∀ a : ℕ, InitialLob T p z (a : V))
    (evenLob : ∀ U : V → Prop, (expanded U).toStruc ⊧* CT0 → Simul.Reg U →
      U (signedPrefix p z) → U (vectorSigma p z 1) →
      ∀ a, (a+1)%2 = 0 → a+1 ≤ p → InitialLob U p z a) :
    ∃ U : V → Prop, (expanded U).toStruc ⊧* CT0 ∧ Simul.Reg U ∧
      let S := fun s => U ((rhoActual test descentMajorant).eval s)
      (expanded S).toStruc ⊧* CT0 ∧ Simul.Reg S ∧
        U (vectorSigma p z 1) ∧ ¬ S (vectorSigma p z 1) := by
  obtain ⟨U,ctU,regU,choice,unique,active⟩ := countable_odd_source_of_standardConsistency
    ct p z hp chosen.1 (markedSeed_standardConsistency_of_lob ct p z hp chosen.2 oddLob)
  have cl := extractClauses U (ctU.models_set (Cbase_sub_CT0 (Or.inr rfl)))
  have θ := theta_of_bounded_entries (raw_bounded_truth_table_CT0 ctU)
  have ind : (expanded U).toStruc ⊧ inductionSentenceRaw sourceCodingB :=
    ctU.models_set (Or.inr ⟨⟨3,sourceCodingB⟩,rfl⟩)
  exact ⟨U,ctU,regU,rhoActual_CT0REG_and_disagree_of_coverage
    ctU cl θ ind test descentMajorant descentMajorant_single p z hit first choice unique active
    (fun s ps => boxed_history_coverage_from_lob ctU p z s ps choice.2 active
      (evenLob U ctU regU choice.2 active))⟩

#print axioms countable_rhoBox_disagreement_from_lob

end PropSnd.NumeralRule.PositiveHistory
