import PropSnd.NumeralRule.PositiveHistoryConcreteCoverage
import PropSnd.NumeralRule.PositiveHistoryInitialLob
import PropSnd.NumeralRule.PositiveHistoryRhoCovered
import PropSnd.NumeralRule.PositiveHistoryVectorParityCT0

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code WitnessVectorBase CountableWitness
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 250000

/-- Uses the *same actual first failure h* to seed the descent and derive
the even initial consistency at h−1. An unrelated nonstandard initially
consistent level is not enough to conclude the required horizon. -/
theorem boxed_history_coverage_from_lob {U : V → Prop}
    (ct : (expanded U).toStruc ⊧* CT0) (p z s : V) (ps : p ≤ s)
    (pref : U (signedPrefix p z)) (active : U (vectorSigma p z 1))
    (lob : ∀ a : V, (a+1)%2 = 0 → a+1 ≤ p → InitialLob U p z a) :
    Nonempty (CoveredHistory U descentMajorant s p (Code.neg (Code.eqn 0 0))
      (historySeed p z) (historySeedBound p z)) := by
  have cl := extractClauses U (ct.models_set (Cbase_sub_CT0 (Or.inr rfl)))
  have θ := theta_of_bounded_entries (raw_bounded_truth_table_CT0 ct)
  have ind : (expanded U).toStruc ⊧ inductionSentenceRaw sourceCodingB :=
    ct.models_set (Or.inr ⟨⟨3,sourceCodingB⟩,rfl⟩)
  obtain ⟨h,hcap,odd,big,hit,minimal⟩ := vectorSigmaOne_first_nonstandard_CT0 ct p z pref active
  let r : V := 2*(h/2)
  have hh : r+1 = h := by
    have ee := div_add_mod h (2:V)
    rw [odd] at ee
    exact ee
  have rb : Nonstandard r := by
    intro n
    apply (add_lt_add_iff_right (1:V)).mp
    rw [hh,←Nat.cast_succ]
    exact big (n+1)
  have even : r%2 = 0 := mod_eq_zero_iff_dvd.mpr ⟨h/2,rfl⟩
  have hr : r < h := by rw [←hh]; exact lt_add_one _
  obtain ⟨a,ae⟩ := (zero_or_succ r).resolve_left (ne_of_gt (by simpa only [Nat.cast_zero] using rb 0))
  have acap : a+1 ≤ p := ae ▸ hr.le.trans hcap
  have aeven : (a+1)%2=0 := ae ▸ even
  have aeLt : a+1<h := ae ▸ hr
  have low := vectorInitialOmega_of_certificates cl θ p z a aeven acap
    (minimal a ((lt_add_one a).trans aeLt)) (minimal (a+1) aeLt)
    (initialRankCertificates_of_lob cl θ p z a (lob a aeven acap))
  have three : (3:V) ≤ r := by exact (rb 3).le
  let R := r-3
  have er : R+3 = r := tsub_add_cancel_of_le three
  have hsource : U (Internal.atCode vectorNamedProvability (R+3+1) (vectorPrefixTheory p z)
      (Code.neg (Code.eqn 0 0))) := by
    rw [Parity.q_exact,FreeGenerator.atCode_eq] at hit
    rwa [er,hh]
  have hinit : ¬ U (Internal.atCode vectorNamedProvability (R+3) (historySeed p z)
      (Code.neg (Code.eqn 0 0))) := by
    have no := (cl.neg _ (Internal.sent_atCode _ _ _ _)).mp low
    rw [historySeed_vector_exact,er,ae]
    exact no
  exact boxed_history_coverage_from_initial ct cl θ ind p z R s ps (er.symm ▸ hr.le.trans hcap)
    pref hsource hinit

/-- All coverage, η semantics, and the final PA-idempotent tag are now
provided by concrete fixed primitive recursive programs. The explicitly
displayed source-level high-rank Löb implication is not assumed proved. -/
theorem rhoBox_CT0REG_of_source_lob {U : V → Prop} (ct : (expanded U).toStruc ⊧* CT0)
    (reg : Simul.Reg U) (test : Program)
    (lob : ∀ p z a : V, test.eval p = 1 → (∀ j < p, test.eval j ≠ 1) →
      CanonicalSignTable p z → U (signedPrefix p z) → U (vectorSigma p z 1) →
      (a+1)%2=0 → a+1≤p → InitialLob U p z a) :
    let S := fun s => U ((rhoActual test descentMajorant).eval s)
    (expanded S).toStruc ⊧* CT0 ∧ Simul.Reg S := by
  apply rhoActual_CT0REG_of_uniform_coverage ct reg test descentMajorant descentMajorant_single
  intro p z hit first chosen active s ps
  exact boxed_history_coverage_from_lob ct p z s ps chosen.2 active
    (fun a parity bound => lob p z a hit first chosen.1 chosen.2 active parity bound)

end PropSnd.NumeralRule.PositiveHistory
