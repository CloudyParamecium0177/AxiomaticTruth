import PropSnd.NumeralRule.PositiveHistoryEtaJoin
import PropSnd.NumeralRule.PositiveHistoryCoveredREG
import PropSnd.NumeralRule.PositiveHistorySeedAcceptance

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code WitnessTable WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- The pointwise meaning on the single active arithmetic branch.
Below the least contradiction code and off-syntax the executable is
identity as required, not merely observationally equal. -/
theorem etaActual_eq_historyExtended {U : V → Prop}
    (cl : Clauses U) (θ : ThetaInduction U)
    (test : Program) (A : Semisentence ℒₒᵣ 4) (p z : V)
    (hit : test.eval p = 1) (first : ∀ j < p, test.eval j ≠ 1)
    (chosen : CanonicalSignTable p z ∧ U (signedPrefix p z))
    (unique : ∀ y, CanonicalSignTable p y ∧ U (signedPrefix p y) → y = z)
    (active : U (vectorSigma p z 1)) (s : V) :
    U ((etaActual test A).eval s) ↔
      historyExtended U A p (Code.neg (Code.eqn 0 0)) (historySeed p z) (historySeedBound p z) s := by
  by_cases hs : Sent s
  · by_cases hp : s < p
    · have nact : (BoundedCutoff.active test).eval s ≠ 1 := by
        intro H
        obtain ⟨j,hj,H⟩ := (BoundedCutoff.inclusive_hit test s).mp H
        exact first j (hj.trans_lt hp) H
      rw [etaActual_fixed test A s (fun h => nact h.2),historyExtended,if_pos (Or.inl hp)]
    · have le : p ≤ s := le_of_not_gt hp
      have firstHit := (BoundedCutoff.inclusive_least test s p).mpr ⟨le,hit,first⟩
      rw [truth_etaActual_active cl θ test A p z s hs firstHit chosen unique,historyExtended,
        if_neg (not_or.mpr ⟨hp,fun H => H hs⟩)]
      simp [active]
  · rw [etaActual_fixed test A s (fun h => hs h.1),historyExtended,if_pos (Or.inr hs)]

theorem etaActual_theta_of_coverage {U : V → Prop}
    (ct : (expanded U).toStruc ⊧* CT0)
    (cl : Clauses U) (θ : ThetaInduction U)
    (ind : (expanded U).toStruc ⊧ PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB)
    (test : Program) (A : Semisentence ℒₒᵣ 4) (single : HistoryMajorantSingle (V:=V) A)
    (p z : V) (hit : test.eval p = 1) (first : ∀ j < p, test.eval j ≠ 1)
    (chosen : CanonicalSignTable p z ∧ U (signedPrefix p z))
    (unique : ∀ y, CanonicalSignTable p y ∧ U (signedPrefix p y) → y = z)
    (active : U (vectorSigma p z 1))
    (cover : ∀ t, p ≤ t → Nonempty (CoveredHistory U A t p (Code.neg (Code.eqn 0 0))
        (historySeed p z) (historySeedBound p z))) :
    ThetaInduction (fun s => U ((etaActual test A).eval s)) := by
  have he : (fun s => U ((etaActual test A).eval s)) =
      historyExtended U A p (Code.neg (Code.eqn 0 0)) (historySeed p z) (historySeedBound p z) := by
    funext s
    exact propext (etaActual_eq_historyExtended cl θ test A p z hit first chosen unique active s)
  rw [he]
  exact historyExtended_theta_seed ct cl θ ind A single p _ _ _ z
    (sentNeg _ sentZeroEq) (historySeed_has_prefix p z) chosen.2 cover


theorem etaActual_CT0REG_of_coverage {U : V → Prop}
    (ct : (expanded U).toStruc ⊧* CT0)
    (cl : Clauses U) (θ : ThetaInduction U)
    (ind : (expanded U).toStruc ⊧ PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB)
    (test : Program) (A : Semisentence ℒₒᵣ 4) (single : HistoryMajorantSingle (V:=V) A)
    (p z : V) (hit : test.eval p = 1) (first : ∀ j < p, test.eval j ≠ 1)
    (chosen : CanonicalSignTable p z ∧ U (signedPrefix p z))
    (unique : ∀ y, CanonicalSignTable p y ∧ U (signedPrefix p y) → y = z)
    (active : U (vectorSigma p z 1))
    (cover : ∀ t, p ≤ t → Nonempty (CoveredHistory U A t p (Code.neg (Code.eqn 0 0))
        (historySeed p z) (historySeedBound p z))) :
    let S := fun s => U ((etaActual test A).eval s)
    (expanded S).toStruc ⊧* CT0 ∧ Simul.Reg S ∧ S (signedPrefix p z) ∧ S (vectorSigma p z 0) := by
  dsimp only
  have he : (fun s => U ((etaActual test A).eval s)) =
      historyExtended U A p (Code.neg (Code.eqn 0 0)) (historySeed p z) (historySeedBound p z) := by
    funext s
    exact propext (etaActual_eq_historyExtended cl θ test A p z hit first chosen unique active s)
  rw [he]
  have hK : ∀ i < len (historySeed p z), Sent (nth (historySeed p z) i) := by
    rw [historySeed_vector_exact]
    exact vectorInitialTheory_sent p z
  have h := historyExtended_CT0REG_of_coverage ct cl θ ind A single p _ _ _ z
    (sentNeg _ sentZeroEq) hK (historySeed_has_prefix p z) chosen.2 cover
  have hold (a : V) (hs : Sent a) (hm : hasEntry (historySeed p z) a) :
      historyExtended U A p (Code.neg (Code.eqn 0 0)) (historySeed p z) (historySeedBound p z) a :=
    historyExtended_accepts_seed cl θ ind A single p _ _ _ z
      (sentNeg _ sentZeroEq) (historySeed_has_prefix p z) chosen.2 cover hs hm
  have sem (a : V) := etaActual_eq_historyExtended cl θ test A p z hit first chosen unique active a
  refine ⟨h.1,h.2,(sem _).mpr (hold _ (signedPrefix_sent z p) (historySeed_has_prefix p z)), ?_⟩
  exact (sem _).mpr (hold _ (vectorSigma_sent p z 0)
    ((vectorSigmaZeroP_exact p z) ▸ historySeed_has_sigmaZero p z))

end PropSnd.NumeralRule.PositiveHistory
