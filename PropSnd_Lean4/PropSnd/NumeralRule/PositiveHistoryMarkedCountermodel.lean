import PropSnd.NumeralRule.PositiveHistoryMarkedConsistency

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Arithmetic.Code
open PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open PropSnd.NumeralRule.WitnessTable PropSnd.NumeralRule.WitnessVectorBase
open PropSnd.NumeralRule.CountableWitness
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] [Countable V]

/-- Reduces the exact countable disagreement model to the cutoff source,
the two standard-rank certificates used in the marked initialization,
and the actual uniform-coverage obligation. -/
theorem countable_rhoActual_disagreement_from_certificates {T : V → Prop}
    (ct : (expanded T).toStruc ⊧* CT0)
    (test : Program) (A : Semisentence ℒₒᵣ 4) (single : HistoryMajorantSingle (V:=V) A)
    (p z : V) (hp : Nonstandard p) (hit : test.eval p = 1) (least : ∀ j < p, test.eval j ≠ 1)
    (chosen : CanonicalSignTable p z ∧ T (signedPrefix p z))
    (cert : ∀ a : ℕ, InitialRankCertificates T p z (a : V))
    (cover : ∀ U : V → Prop, (expanded U).toStruc ⊧* CT0 → Simul.Reg U →
      U (signedPrefix p z) → U (vectorSigma p z 1) →
      ∀ t, p ≤ t → Nonempty (CoveredHistory U A t p (Code.neg (Code.eqn 0 0))
        (historySeed p z) (historySeedBound p z))) :
    ∃ U : V → Prop, (expanded U).toStruc ⊧* CT0 ∧ Simul.Reg U ∧
      let S := fun s => U ((rhoActual test A).eval s)
      (expanded S).toStruc ⊧* CT0 ∧ Simul.Reg S ∧
        U (vectorSigma p z 1) ∧ ¬ S (vectorSigma p z 1) := by
  obtain ⟨U,ctU,regU,choice,unique,active⟩ := countable_odd_source_of_standardConsistency
    ct p z hp chosen.1 (markedSeed_standardConsistency ct p z hp chosen.2 cert)
  have clU := extractClauses U (ctU.models_set (Cbase_sub_CT0 (Or.inr rfl)))
  have θU := theta_of_bounded_entries (raw_bounded_truth_table_CT0 ctU)
  have indU : (expanded U).toStruc ⊧ inductionSentenceRaw sourceCodingB :=
    ctU.models_set (Or.inr ⟨⟨3,sourceCodingB⟩,rfl⟩)
  exact ⟨U,ctU,regU,rhoActual_CT0REG_and_disagree_of_coverage
    ctU clU θU indU test A single p z hit least choice unique active
    (cover U ctU regU choice.2 active)⟩

#print axioms countable_rhoActual_disagreement_from_certificates

end PropSnd.NumeralRule.PositiveHistory
