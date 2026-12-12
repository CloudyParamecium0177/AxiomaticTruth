import PropSnd.NumeralRule.PositiveHistoryVectorParity
import PropSnd.NumeralRule.InternalRankBaseTransport
import PropSnd.NumeralRule.PositiveHistoryInitGuard
import PropSnd.NumeralRule.PositiveHistoryInitLow
import PropSnd.NumeralRule.PositiveHistoryRankMonotonicity
import PropSnd.NumeralRule.PositiveHistoryRankDeduction
import PropSnd.NumeralRule.PositiveHistoryRankMP

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Arithmetic.Code PropSnd.Hilbert
open PropSnd.NumeralRule.CountableWitness PropSnd.NumeralRule.WitnessTable
open PropSnd.NumeralRule.WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- The two remaining source-level implications: literal Löb and one-rank lift of the predecessor's consistency. -/
noncomputable def InitialRankCertificates (T : V → Prop) (p z a : V) : Prop :=
  let D := vectorPrefixTheory p z
  let b := vectorNamedProvability
  let r := a+1
  let w := Code.neg (Code.eqn 0 0)
  let q := Parity.q b D r
  let prev := Code.neg (Parity.q b D a)
  let P := fun u => T (Internal.atCode b r D u)
  (P (Code.imp q w) → T q) ∧ (T prev → P prev)

/-- Initial Ω at the parity predecessor, given precisely the remaining
Löb and step truth implications. Deduction, modus ponens, ordinary guard,
lower prefix and base monotonicity are supplied by verified actual code. -/
theorem vectorInitialOmega_of_certificates {T : V → Prop}
    (cl : Clauses T) (θ : ThetaInduction T) (p z a : V)
    (he : (a+1)%2=0) (hle : a+1≤p)
    (hprev : ¬T (Parity.q vectorNamedProvability (vectorPrefixTheory p z) a))
    (hnow : ¬T (Parity.q vectorNamedProvability (vectorPrefixTheory p z) (a+1)))
    (cert : InitialRankCertificates T p z a) :
    T (Code.neg (Internal.atCode vectorNamedProvability (a+1) (vectorInitialTheory p z)
  (Code.neg (Code.eqn 0 0)))) := by
  let D := vectorPrefixTheory p z
  let b := vectorNamedProvability
  let q := Parity.q b D (a+1)
  let C := Parity.pre b D (a+1)
  let prev := Code.neg (Parity.q b D a)
  let B := concat D q
  let w : V := Code.neg (Code.eqn 0 0)
  let σ := vectorSigma p z 0
  let P := fun K u => T (Internal.atCode b (a+1) K u)
  obtain ⟨lob,step⟩ := cert
  have hC : Sent C := Parity.sent_pre b D (a+1)
  have hprevS : Sent prev := sentNeg _ (Parity.sent_q b D a)
  have hσ : Sent σ := vectorSigma_sent p z 0
  have hq : Sent q := Parity.sent_q _ _ _
  have hw : Sent w := sentNeg _ sentZeroEq
  have dq : P B w → P D (Code.imp q w) :=
    truth_rank_deduction_forward cl θ (a+1) D q w hq hw
  have dσ : P (vectorInitialTheory p z) w → P D (Code.imp σ w) :=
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
    truth_rank_succ_postcompose cl B a C σ hC hσ (vector_even_guard D (a+1) p he hle) (hBmon _ tC)
  apply (cl.neg _ (Internal.sent_atCode b (a+1) (vectorInitialTheory p z) w)).mpr
  intro h
  exact hnow (lob (dq (mp ts (hBmon _ (dσ h)))))

theorem vectorInitialChoice_of_initialOmega {T : V → Prop}
    (cl : Clauses T) (θ : ThetaInduction T) (s p z a bound : V) (hp : p ≤ s)
    (hr : Nonstandard (a+1))
    (hΩ : T (Code.neg (Internal.atCode vectorNamedProvability (a+1) (vectorInitialTheory p z)
  (Code.neg (Code.eqn 0 0))))) :
    ∃ j v, Semiformula.Eval (expanded T)
      ![vectorInitialTheory p z,bound,Code.neg (Code.eqn 0 0),p,j,v] Empty.elim
  (historyChoice vectorNamedProvability validFormula updateFormula) :=
  historyChoice_of_internalConsistency cl θ s (vectorInitialTheory p z) bound _ p (a+1) hp hr
    (vectorInitialTheory_sent p z) (sentNeg _ sentZeroEq) hΩ

/-- The odd source guard supplies an actual even nonstandard rank and
the two lower negative rank queries. It is not a standard rank choice. -/
theorem vectorInitialRank_of_source {T : V → Prop}
    (cl : Clauses T) (θ : ThetaInduction T) (p z : V)
    (ordinary : ∀ w, Sent w → VBase (vectorPrefixTheory p z) w → T w)
    (hσ : T (vectorSigma p z 1)) :
    ∃ a : V, (a+1)%2=0 ∧ a+1≤p ∧ Nonstandard (a+1) ∧
      ¬T (Parity.q vectorNamedProvability (vectorPrefixTheory p z) a) ∧
      ¬T (Parity.q vectorNamedProvability (vectorPrefixTheory p z) (a+1)) := by
  obtain ⟨h,hcap,hodd,hbig,_,hmin⟩ :=
    vectorSigmaOne_first_nonstandard cl θ p z ordinary hσ
  let r : V := 2*(h/2)
  have hh : r+1 = h := by
    have e := div_add_mod h (2:V)
    rw [hodd] at e
    exact e
  have hr : Nonstandard r := by
    intro n
    apply (add_lt_add_iff_right (1:V)).mp
    rw [hh,← Nat.cast_succ]
    exact hbig (n+1)
  have hEven : r%2=0 := mod_eq_zero_iff_dvd.mpr ⟨h/2,rfl⟩
  have hlt : r < h := by rw [← hh]; exact lt_add_one r
  obtain ⟨a,ha⟩ := (zero_or_succ r).resolve_left (ne_of_gt (by simpa only [Nat.cast_zero] using hr 0))
  refine ⟨a,ha ▸ hEven,ha ▸ hlt.le.trans hcap,ha ▸ hr,?_ ,ha ▸ hmin r hlt⟩
  exact hmin a ((lt_add_one a).trans (ha ▸ hlt : a+1<h))

/-- Conditional endpoint for the whole initial stop exclusion. The only
paper-specific assumptions not supplied are the exact checked rank targets. -/
theorem vectorInitialChoice_from_source {T : V → Prop}
    (cl : Clauses T) (θ : ThetaInduction T) (s p z bound : V) (hp : p≤s)
    (ordinary : ∀ w, Sent w → VBase (vectorPrefixTheory p z) w → T w)
    (hσ : T (vectorSigma p z 1))
    (cert : ∀ a : V, (a+1)%2=0 → a+1≤p → InitialRankCertificates T p z a) :
    ∃ j v, Semiformula.Eval (expanded T)
      ![vectorInitialTheory p z,bound,Code.neg (Code.eqn 0 0),p,j,v] Empty.elim
      (historyChoice vectorNamedProvability validFormula updateFormula) := by
  obtain ⟨a,he,hb,hr,hprev,hnow⟩ := vectorInitialRank_of_source cl θ p z ordinary hσ
  exact vectorInitialChoice_of_initialOmega cl θ s p z a bound hp hr
    (vectorInitialOmega_of_certificates cl θ p z a he hb hprev hnow (cert a he hb))

end PropSnd.NumeralRule.PositiveHistory
