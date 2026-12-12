import PropSnd.NumeralRule.NativeAtomicTransportPR

namespace PropSnd.NumeralRule.NativeAtomicTransportPR
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic NativeOpen FinitePAProof NativeEqualityTransportFoldPR NativeTermEqualityLeafPR
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne

/-- Actual checker sequent of substitution transport. -/
def fullEqualityTransportTargetP : Program :=
  let A := Program.fst .arg
  let t := Program.fst (.snd .arg)
  let u := Program.snd (.snd .arg)
  let eq := rawEqP t u
  let left := Program.call substs1P (.pair t A)
  let right := Program.call substs1P (.pair u A)
  .ins (.call nativeNegProgram eq) (.ins (.call nativeNegProgram left) (.ins right .zero))

set_option maxHeartbeats 700000 in
theorem fullEqualityTransportTargetP_exact {A t u : V}
    (hA : IsSemiformula ℒₒᵣ 1 A) (ht : IsTerm ℒₒᵣ t) (hu : IsTerm ℒₒᵣ u) :
    fullEqualityTransportTargetP.eval ⟪A,t,u⟫ =
      transportContext (neg ℒₒᵣ (qqEQ t u)) (substs1 ℒₒᵣ t A) (substs1 ℒₒᵣ u A) := by
  let T : Bootstrapping.Term V ℒₒᵣ := ⟨t,ht⟩
  let U : Bootstrapping.Term V ℒₒᵣ := ⟨u,hu⟩
  have hEq : IsFormula ℒₒᵣ (qqEQ t u) := (T ≐ U).isSemiformula_zero
  have hNegEq : nativeNegProgram.eval (qqEQ t u) = neg ℒₒᵣ (qqEQ t u) :=
    nativeNegCode_exact hEq.isUFormula
  have hNegL : nativeNegProgram.eval (substs1 ℒₒᵣ t A) = neg ℒₒᵣ (substs1 ℒₒᵣ t A) :=
    nativeNegCode_exact (IsSemiformula.substs1 ht hA).isUFormula
  simp [fullEqualityTransportTargetP,transportContext,rawEqP_exact,
    substs1P_exact ht hA,substs1P_exact hu hA,hNegEq,hNegL,singleton_eq_insert,emptyset_def]

/-- PA proves that this primitive-recursive formula-equality transporter
returns a derivation accepted by its own arithmetized checker, on the
exact delimited domain of native term/formula codes. -/
def verifiesFullEqualityTransport : Sentence ℒₒᵣ :=
  “∀ A t u q p, !(isSemiformula ℒₒᵣ).sigma 1 A ∧ !(isSemiterm ℒₒᵣ).sigma 0 t ∧
    !(isSemiterm ℒₒᵣ).sigma 0 u ∧ !pairDef q t u ∧ !pairDef p A q →
    ∃ code seq, !fullEqualityTransportP.graph code p ∧ !fullEqualityTransportTargetP.graph seq p ∧
      !((𝗣𝗔 : ArithmeticTheory).derivationOf).sigma code seq”

set_option allowUnsafeReducibility true
attribute [local irreducible] fullEqualityTransportP fullEqualityTransportTargetP
set_option maxHeartbeats 1000000 in
theorem paVerifiesFullEqualityTransport : (𝗣𝗔 : ArithmeticTheory) ⊢ verifiesFullEqualityTransport := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [verifiesFullEqualityTransport,models_iff,(Program.impl _).spec.iff]
  intro a t u q p hA ht hu hq hp
  subst q p
  change (𝗣𝗔 : ArithmeticTheory).DerivationOf (fullEqualityTransportP.eval _)
    (fullEqualityTransportTargetP.eval _)
  rw [fullEqualityTransportTargetP_exact hA ht hu]
  exact fullEqualityTransportP_checked hA ht hu

end
end PropSnd.NumeralRule.NativeAtomicTransportPR
