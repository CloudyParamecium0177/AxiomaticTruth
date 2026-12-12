import PropSnd.NumeralRule.PositiveHistoryEtaJoin

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code WitnessTable WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem etaActual_true_iff_source_of_inactive {U : V → Prop}
    (cl : Clauses U) (θ : ThetaInduction U)
    (test : Program) (A : Semisentence ℒₒᵣ 4) (p z : V)
    (hit : test.eval p = 1) (first : ∀ j < p, test.eval j ≠ 1)
    (chosen : CanonicalSignTable p z ∧ U (signedPrefix p z))
    (unique : ∀ y, CanonicalSignTable p y ∧ U (signedPrefix p y) → y = z)
    (inactive : ¬ U (vectorSigma p z 1)) (s : V) :
    U ((etaActual test A).eval s) ↔ U s := by
  by_cases hs : Sent s
  · by_cases hp : s < p
    · have nact : (BoundedCutoff.active test).eval s ≠ 1 := by
        intro H
        obtain ⟨j,hj,H⟩ := (BoundedCutoff.inclusive_hit test s).mp H
        exact first j (hj.trans_lt hp) H
      rw [etaActual_fixed test A s (fun h => nact h.2)]
    · have firstHit := (BoundedCutoff.inclusive_least test s p).mpr ⟨le_of_not_gt hp,hit,first⟩
      rw [truth_etaActual_active cl θ test A p z s hs firstHit chosen unique]
      simp [inactive]
  · rw [etaActual_fixed test A s (fun h => hs h.1)]

noncomputable def rhoActual (test : Program) (A : Semisentence ℒₒᵣ 4) : Program :=
  Tags.retractProgram (etaActual test A) (BoundedCutoff.active test)

theorem rhoActual_primrec (test : Program) (A : Semisentence ℒₒᵣ 4) :
    Primrec (Native.run (rhoActual test A)) :=
  Tags.retract_primrec _ _

theorem rhoActual_sent (test : Program) (A : Semisentence ℒₒᵣ 4) {s : V} (hs : Sent s) :
    Sent ((rhoActual test A).eval s) :=
  Tags.retract_preserves_sent _ _ (fun _ h => etaActual_sent test A h) hs

theorem rhoActual_paIdempotent (test : Program) (A : Semisentence ℒₒᵣ 4) :
    𝗣𝗔 ⊢ Tags.idempotenceSentence (rhoActual test A) :=
  BoundedCutoff.paTaggedIdempotent (etaActual test A) test

theorem rhoActual_truth_eq_eta {U : V → Prop}
    (test : Program) (A : Semisentence ℒₒᵣ 4)
    (ab : AtomBool U) (ab' : AtomBool (fun s => U ((etaActual test A).eval s)))
    (stable : ∀ s : V, U ((etaActual test A).eval ((etaActual test A).eval s)) ↔ U ((etaActual test A).eval s))
    (s : V) : U ((rhoActual test A).eval s) ↔ U ((etaActual test A).eval s) :=
  Tags.truth_retract _ _ (fun _ h => etaActual_sent test A h) (etaActual_fixed test A) ab ab' stable s

end PropSnd.NumeralRule.PositiveHistory
