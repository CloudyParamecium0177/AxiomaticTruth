import PropSnd.NumeralRule.PositiveHistoryMarkedSource
import PropSnd.NumeralRule.PositiveHistoryVectorInitialization

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Arithmetic.Code
open PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open PropSnd.NumeralRule.WitnessTable PropSnd.NumeralRule.WitnessVectorBase
open PropSnd.NumeralRule.NamedEncode PropSnd.NumeralRule.CountableWitness
open PropSnd.NumeralRule.NativeLiteralConsistencyImp
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
set_option maxHeartbeats 1200000

/-- The actual native odd guard from the lower prefix, when the last
literal premise already is the displayed odd-level query. -/
theorem vector_odd_guard (D r p : V) (hr : r%2=1) (hcap : r≤p) :
    VBase (concat D (Parity.q vectorNamedProvability D r))
      (Code.imp (Parity.pre vectorNamedProvability D r)
        (Parity.sigma vectorNamedProvability D 1 p)) := by
  let q := Parity.q vectorNamedProvability D r
  let C := Parity.pre vectorNamedProvability D r
  let B := concat D q
  let s := Parity.sigma vectorNamedProvability D 1 p
  have hP : VBase (concat B C) (Code.imp (Code.and q C) s) := by
    apply vector_of_native_PA
    rw [← Parity.hit_exact vectorNamedProvability D r]
    exact Parity.native_hit_to_sigma vectorNamedProvability D 1 r p hr hcap
  have hC : Sent C := Parity.sent_pre _ _ _
  apply (vector_base_deduction hC).mp
  exact vector_base_mp hP (vector_base_and
    (vector_base_append_mono B C q (vector_base_axiom D q)) (vector_base_axiom B C))

/-- The odd counterpart of the even seed construction. Both proofs use
the identical checker and exact literal higher-rank queries. -/
theorem markedOmega_of_initialRankCertificates {T : V → Prop}
    (cl : Clauses T) (θ : ThetaInduction T) (p z a : V)
    (hod : (a+1)%2=1) (hle : a+1≤p)
    (hprev : ¬T (Parity.q vectorNamedProvability (vectorPrefixTheory p z) a))
    (hnow : ¬T (Parity.q vectorNamedProvability (vectorPrefixTheory p z) (a+1)))
    (cert : InitialRankCertificates T p z a) :
    ¬ T (Internal.atCode vectorNamedProvability (a+1) (markedSeed p z)
      (Code.neg (Code.eqn 0 0))) := by
  let D := vectorPrefixTheory p z
  let b := vectorNamedProvability
  let q := Parity.q b D (a+1)
  let C := Parity.pre b D (a+1)
  let prev := Code.neg (Parity.q b D a)
  let B := concat D q
  let w : V := Code.neg (Code.eqn 0 0)
  let σ := vectorSigma p z 1
  let P := fun K u => T (Internal.atCode b (a+1) K u)
  obtain ⟨lob,step⟩ := cert
  have hC : Sent C := Parity.sent_pre b D (a+1)
  have hprevS : Sent prev := sentNeg _ (Parity.sent_q b D a)
  have hσ : Sent σ := vectorSigma_sent p z 1
  have hq : Sent q := Parity.sent_q _ _ _
  have hw : Sent w := sentNeg _ sentZeroEq
  have dq : P B w → P D (Code.imp q w) :=
    truth_rank_deduction_forward cl θ (a+1) D q w hq hw
  have dσ : P (markedSeed p z) w → P D (Code.imp σ w) :=
    truth_rank_deduction_forward cl θ (a+1) D σ w hσ hw
  have mp : P B σ → P B (Code.imp σ w) → P B w :=
    truth_rank_succ_mp cl θ a B σ w hσ hw
  have hBmon : ∀ u, P D u → P B u :=
    Internal.truth_atCode_transport_base cl θ b b D B (a+1)
      (fun u _ => vector_base_append_mono D q u)
  have tPrev : P D prev := step ((cl.neg _ (Parity.sent_q b D a)).mpr hprev)
  have tC : P D C :=
    truth_rank_succ_postcompose cl D a prev C hprevS hC (vector_low_through D a) tPrev
  have ts : P B σ :=
    truth_rank_succ_postcompose cl B a C σ hC hσ (vector_odd_guard D (a+1) p hod hle)
      (hBmon _ tC)
  intro h
  exact hnow (lob (dq (mp ts (hBmon _ (dσ h)))))

open private vectorPrefix_nth from PropSnd.NumeralRule.PositiveHistoryVectorParity

/-- The required odd-seed consistency uses only ordinary soundness at
external standard ranks. It does not presuppose a uniformly sound
internal numeral hierarchy in the source. -/
theorem markedSeed_standardConsistency {T : V → Prop}
    (ct : (expanded T).toStruc ⊧* CT0) (p z : V) (hp : Nonstandard p)
    (pref : T (signedPrefix p z))
    (cert : ∀ a : ℕ, InitialRankCertificates T p z (a : V)) :
    ∀ n : ℕ, ¬ Level VBase n (markedSeed p z) (Code.neg (Code.eqn 0 0)) := by
  have cl := extractClauses T (ct.models_set (Cbase_sub_CT0 (Or.inr rfl)))
  have θ := theta_of_bounded_entries (raw_bounded_truth_table_CT0 ct)
  let D := vectorPrefixTheory p z
  let w : V := Code.neg (Code.eqn 0 0)
  have hd : ∀ i < len D, Sent (nth D i) ∧ T (nth D i) := by
    intro i hi
    rw [vectorPrefix_nth p z i hi]
    exact ⟨signedPrefix_sent z p,pref⟩
  have noQuery (a : ℕ) : ¬ T (Parity.q vectorNamedProvability D (a : V)) := by
    rw [Parity.q_exact,FreeGenerator.atCode_eq]
    intro h
    have h' : Level VBase a D w :=
      (Internal.truth_atCode_standard cl vectorNamedProvability a D w).mp h
    exact (cl.neg _ sentZeroEq).mp (vector_named_level_sound ct hd a h') cl.atomTrue
  intro n h
  let a : ℕ := 2*(n+1)
  have odd : ((a:V)+1)%2=1 := by
    rw [show (a:V) = 2*((n:V)+1) by simp [a]]
    rw [add_comm,mod_add_mul' _ _ (zero_lt_two : (0:V)<2)]
    exact mod_eq_self_of_lt one_lt_two
  have bound : (a:V)+1≤p := by
    rw [← Nat.cast_succ]
    exact (hp (a+1)).le
  have d := markedOmega_of_initialRankCertificates cl θ p z (a:V) odd bound
    (noQuery a) (by rw [← Nat.cast_succ]; exact noQuery (a+1)) (cert a)
  have hnr : n ≤ a+1 := by dsimp [a]; omega
  have h' := (Internal.truth_atCode_standard cl vectorNamedProvability (a+1) (markedSeed p z) w).mpr
    (level_mono VBase hnr h)
  exact d (by rw [← Nat.cast_succ]; exact h')

#print axioms markedSeed_standardConsistency
#print axioms vector_odd_guard
#print axioms markedOmega_of_initialRankCertificates

end PropSnd.NumeralRule.PositiveHistory
