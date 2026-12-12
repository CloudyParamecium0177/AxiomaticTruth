import PropSnd.NumeralRule.PositiveHistoryMarkedCountermodel
import PropSnd.NumeralRule.PositiveHistoryNegativeStep
import PropSnd.NumeralRule.PositiveHistoryVectorParityCT0

/-! Source initialization now requires only the literal Löb input. The
negative step is proved at arbitrary internal ranks in the same source. -/
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Arithmetic.Code
open PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open PropSnd.NumeralRule.WitnessTable PropSnd.NumeralRule.WitnessVectorBase
open PropSnd.NumeralRule.CountableWitness
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

open private vectorPrefix_nth from PropSnd.NumeralRule.PositiveHistoryVectorParity

noncomputable def InitialLob (T : V → Prop) (p z a : V) : Prop :=
  let D := vectorPrefixTheory p z
  let b := vectorNamedProvability
  let r := a+1
  let w := Code.neg (Code.eqn 0 0)
  let q := Parity.q b D r
  T (Internal.atCode b r D (Code.imp q w)) → T q

theorem initialRankCertificates_of_lob {T : V → Prop} (cl : Clauses T) (θ : ThetaInduction T)
    (p z a : V) (hl : InitialLob T p z a) :
    InitialRankCertificates T p z a :=
  ⟨hl,parity_literal_step cl θ (vectorPrefixTheory p z) a⟩

theorem markedSeed_standardConsistency_of_lob {T : V → Prop}
    (ct : (expanded T).toStruc ⊧* CT0) (p z : V) (hp : Nonstandard p)
    (pref : T (signedPrefix p z)) (cert : ∀ a : ℕ, InitialLob T p z (a : V)) :
    ∀ n : ℕ, ¬ Level VBase n (markedSeed p z) (Code.neg (Code.eqn 0 0)) := by
  have cl := extractClauses T (ct.models_set (Cbase_sub_CT0 (Or.inr rfl)))
  have θ := theta_of_bounded_entries (raw_bounded_truth_table_CT0 ct)
  exact markedSeed_standardConsistency ct p z hp pref
    (fun a => initialRankCertificates_of_lob cl θ p z a (cert a))

theorem vectorInitialOmega_from_source_of_lob {T : V → Prop}
    (ct : (expanded T).toStruc ⊧* CT0) (p z : V)
    (pref : T (signedPrefix p z)) (active : T (vectorSigma p z 1))
    (lob : ∀ a : V, (a+1)%2=0 → a+1≤p → InitialLob T p z a) :
    ∃ a : V, Nonstandard (a+1) ∧
      T (Code.neg (Internal.atCode vectorNamedProvability (a+1) (vectorInitialTheory p z)
        (Code.neg (Code.eqn 0 0)))) := by
  have cl := extractClauses T (ct.models_set (Cbase_sub_CT0 (Or.inr rfl)))
  have θ := theta_of_bounded_entries (raw_bounded_truth_table_CT0 ct)
  have ord : ∀ w, Sent w → VBase (vectorPrefixTheory p z) w → T w := by
    intro w hw h
    refine vector_named_finite_reflection ct (fun i hi => ?_) hw h
    rw [vectorPrefix_nth p z i hi]
    exact ⟨signedPrefix_sent z p,pref⟩
  obtain ⟨a,he,hb,hr,hprev,hnow⟩ := vectorInitialRank_of_source cl θ p z ord active
  exact ⟨a,hr,vectorInitialOmega_of_certificates cl θ p z a he hb hprev hnow
    (initialRankCertificates_of_lob cl θ p z a (lob a he hb))⟩

#print axioms markedSeed_standardConsistency_of_lob
#print axioms vectorInitialOmega_from_source_of_lob

end PropSnd.NumeralRule.PositiveHistory
