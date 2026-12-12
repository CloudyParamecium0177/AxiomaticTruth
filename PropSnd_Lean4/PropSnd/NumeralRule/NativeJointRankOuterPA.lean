import PropSnd.NumeralRule.NativeJointRankOuterPR
import PropSnd.NumeralRule.NativeOpenRankAndCode

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeOpen PositiveHistory
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4800
set_option maxHeartbeats 1700000
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)

attribute [local irreducible] rankOuterClosureP rankOuterSequentP openRankAndCodeP
/-- Every input tuple is just i, K, and the actual sequent proof d.
The exact case sequent and successor target are computed independently of d. -/
def successorRankTargetP : Program :=
  .call openRankAndCodeP (.pair (.plus (.fst .arg) .one) (.snd .arg))

def successorRankOuterP : Program :=
  .call rankOuterClosureP (.pair (.call successorRankTargetP (.fst .arg)) (.snd .arg))

theorem successorRankTargetP_exact (i K : V) :
    successorRankTargetP.eval ⟪i,K⟫ = (openRankAnd (i+1) K).val := by
  simp [successorRankTargetP,openRankAndCodeP_exact]

theorem successorRankOuterP_primrec : Primrec (Native.run successorRankOuterP) := Native.run_primrec _

def verifySuccessorOuter : Sentence ℒₒᵣ :=
  “∀ i K d x t s, !pairDef x i K → !successorRankTargetP.graph t x →
    !rankOuterSequentP.graph s t → !PA.derivationOf.sigma d s →
    ∃ y e, !pairDef y x d ∧ !successorRankOuterP.graph e y ∧ !PA.proof.sigma e t”

theorem paVerifiesSuccessorOuter : (𝗣𝗔 : ArithmeticTheory) ⊢ verifySuccessorOuter := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] verifySuccessorOuter
  simp [verifySuccessorOuter,(Program.impl _).spec.iff]
  intro i K d x t s hx ht hs h
  subst x t s
  change PA.DerivationOf d (rankOuterSequentP.eval (successorRankTargetP.eval ⟪i,K⟫)) at h
  change PA.Proof (successorRankOuterP.eval ⟪⟪i,K⟫,d⟫) (successorRankTargetP.eval ⟪i,K⟫)
  rw [successorRankTargetP_exact,openRankCaseSequent_checked] at h
  simp only [successorRankOuterP,Program.eval_call,Program.eval_pair,Program.eval_fst,
    Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair,successorRankTargetP_exact]
  exact (proof_empty _ _).mp (jointRankOuter_checked (i+1) K d h)

end
end PropSnd.NumeralRule.NativeJointTerminal
