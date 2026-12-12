import PropSnd.NumeralRule.PositiveHistoryEtaExtended
import PropSnd.NumeralRule.PositiveHistoryRho
import PropSnd.NumeralRule.ParityNativeIncompatible
import PropSnd.NumeralRule.WitnessVectorSound
import PropSnd.NumeralRule.NativeLiteralConsistencyImp

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open PropSnd.NumeralRule.NativeLiteralConsistencyImp
open scoped LO.FirstOrder.Arithmetic
open Code WitnessTable WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne

/-- Once actual uniform coverage is established, the literal η and ρ
implement the same transformed predicate and actually reverse the selected
odd parity sentence. No additional stability hypothesis is assumed here. -/
theorem rhoActual_CT0REG_and_disagree_of_coverage {U : V → Prop}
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
    let S := fun s => U ((rhoActual test A).eval s)
    (expanded S).toStruc ⊧* CT0 ∧ Simul.Reg S ∧
      U (vectorSigma p z 1) ∧ ¬ S (vectorSigma p z 1) := by
  let S := fun s => U ((etaActual test A).eval s)
  have h₁ : (expanded S).toStruc ⊧* CT0 ∧ Simul.Reg S ∧ S (signedPrefix p z) ∧ S (vectorSigma p z 0) :=
    etaActual_CT0REG_of_coverage ct cl θ ind test A single p z hit first chosen unique active cover
  obtain ⟨ctS,reg,truthPrefix,truthEven⟩ := h₁
  have clS := extractClauses S (ctS.models_set (Cbase_sub_CT0 (Or.inr rfl)))
  have θS := theta_of_bounded_entries (raw_bounded_truth_table_CT0 ctS)
  have indS : (expanded S).toStruc ⊧ PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB :=
    ctS.models_set (Or.inr ⟨⟨3,sourceCodingB⟩,rfl⟩)
  have noOdd : ¬ S (vectorSigma p z 1) := by
    have pr := Parity.native_sigma_incompatible vectorNamedProvability (vectorPrefixTheory p z) p
    have hEven := vectorSigma_sent p z 0
    have hOdd := vectorSigma_sent p z 1
    have both := sentAnd _ _ hEven hOdd
    have reflected : S (Code.neg (Code.and (vectorSigma p z 0) (vectorSigma p z 1))) := by
      apply vector_named_finite_reflection ctS (k:=(0:V)) (fun i hi => by simp at hi) (sentNeg _ both)
      exact vector_of_native_PA pr
    intro yes
    exact (clS.neg _ both).mp reflected ((clS.and _ _ hEven hOdd).mpr ⟨truthEven,yes⟩)
  have choiceS : CanonicalSignTable p z ∧ S (signedPrefix p z) := ⟨chosen.1,truthPrefix⟩
  have uniqueS : ∀ y, CanonicalSignTable p y ∧ S (signedPrefix p y) → y = z := by
    obtain ⟨y,_,h⟩ := unique_true_signedPrefix clS θS indS p
    intro a ha
    exact (h a ha).trans (h z choiceS).symm
  have still : ∀ s : V, S ((etaActual test A).eval s) ↔ S s :=
    etaActual_true_iff_source_of_inactive clS θS test A p z hit first choiceS uniqueS noOdd
  have eq : (fun s => U ((rhoActual test A).eval s)) = S := by
    funext s
    exact propext (rhoActual_truth_eq_eta test A cl.toAtomBool clS.toAtomBool still s)
  dsimp only
  rw [eq]
  exact ⟨ctS,reg,active,fun h => noOdd
    ((rhoActual_truth_eq_eta test A cl.toAtomBool clS.toAtomBool still _).mp h)⟩


/-- Particular arithmetic test and majorant may be supplied separately.
The sole remaining semantic construction premise is actual coverage
for each active source branch, not assumed truth preservation. -/
theorem rhoActual_CT0REG_of_uniform_coverage {U : V → Prop}
    (ct : (expanded U).toStruc ⊧* CT0) (reg : Simul.Reg U)
    (test : Program) (A : Semisentence ℒₒᵣ 4) (single : HistoryMajorantSingle (V:=V) A)
    (cover : ∀ p z : V, test.eval p = 1 → (∀ j < p, test.eval j ≠ 1) →
      (CanonicalSignTable p z ∧ U (signedPrefix p z)) → U (vectorSigma p z 1) →
      ∀ t, p ≤ t → Nonempty (CoveredHistory U A t p (Code.neg (Code.eqn 0 0))
        (historySeed p z) (historySeedBound p z))) :
    let S := fun s => U ((rhoActual test A).eval s)
    (expanded S).toStruc ⊧* CT0 ∧ Simul.Reg S := by
  dsimp only
  have cl := extractClauses U (ct.models_set (Cbase_sub_CT0 (Or.inr rfl)))
  have θ := theta_of_bounded_entries (raw_bounded_truth_table_CT0 ct)
  have ind : (expanded U).toStruc ⊧ PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB :=
    ct.models_set (Or.inr ⟨⟨3,sourceCodingB⟩,rfl⟩)
  by_cases hh : ∃ s : V, test.eval s = 1
  · obtain ⟨s,hs⟩ := hh
    rcases BoundedCutoff.scan_cases test (s+1) with h0 | ⟨p,_,_,h,first⟩
    · exact (h0.2 s (lt_add_one s) hs).elim
    · obtain ⟨z,chosen,unique⟩ := unique_true_signedPrefix cl θ ind p
      by_cases active : U (vectorSigma p z 1)
      · have N := rhoActual_CT0REG_and_disagree_of_coverage ct cl θ ind test A single p z h first
          chosen unique active (cover p z h first chosen active)
        exact ⟨N.1,N.2.1⟩
      · have off := etaActual_true_iff_source_of_inactive cl θ test A p z h first chosen unique active
        have eq : (fun s => U ((etaActual test A).eval s)) = U := by
          funext e
          exact propext (off e)
        have ab' : AtomBool (fun s => U ((etaActual test A).eval s)) := eq.symm ▸ cl.toAtomBool
        have ar : (fun s => U ((rhoActual test A).eval s)) = U := by
          funext e
          exact propext ((rhoActual_truth_eq_eta test A cl.toAtomBool ab'
            (fun x => off ((etaActual test A).eval x)) e).trans (off e))
        rw [ar]
        exact ⟨ct,reg⟩
  · have ar : (fun s => U ((rhoActual test A).eval s)) = U := by
      funext e
      rw [rhoActual,BoundedCutoff.retract_of_no_hit _ _ _ (fun j _ hj => hh ⟨j,hj⟩)]
    rw [ar]
    exact ⟨ct,reg⟩

end PropSnd.NumeralRule.PositiveHistory
