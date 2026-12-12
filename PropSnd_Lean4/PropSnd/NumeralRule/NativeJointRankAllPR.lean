import PropSnd.NumeralRule.NativeJointRankSuccessorPR
import PropSnd.NumeralRule.NativeJointRankFoldPR
import PropSnd.NumeralRule.NativeOpenRankAndZeroPR

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram NativeFixedNormalize NativeOpenRankMono
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) := Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev T (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V:=V) (L:=ℒₒᵣ)
open PositiveHistory WitnessVectorBase NativeInheritedArithmetic JointChart

attribute [local irreducible] rankProofFoldP rankSuccessorP openRankAndZeroStateP openRankAndCodeP
/-- A single standard first-order recursion, including rank zero. -/
def allRankAndP : Program := rankProofFoldP (.fst openRankAndZeroStateP) rankSuccessorP

theorem allRankAndP_primrec : Primrec (Native.run allRankAndP) := Native.run_primrec _

theorem allRankAndP_checked (i K : V) :
    Proof 0 (allRankAndP.eval ⟪i,K⟫) (openRankAnd i K).val := by
  rw [← openRankAndCodeP_exact]
  refine rankProofFoldP_checked (.fst openRankAndZeroStateP) rankSuccessorP openRankAndCodeP K ?_ ?_ i
  · rw [openRankAndCodeP_exact,Program.eval_fst]
    have hz := openRankAndZeroStateP_checked K
    exact hz.1 ▸ hz.2
  · intro j d hd
    rw [openRankAndCodeP_exact] at hd ⊢
    exact rankSuccessorP_checked j K d hd

def rankAndVerification : Sentence ℒₒᵣ :=
  “∀ i K, ∃ x d t, !pairDef x i K ∧ !allRankAndP.graph d x ∧
    !openRankAndCodeP.graph t x ∧ !PA.proof.sigma d t”

theorem paVerifiesAllRankAnd : (𝗣𝗔 : ArithmeticTheory) ⊢ rankAndVerification := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] rankAndVerification
  simp [rankAndVerification,(Program.impl _).spec.iff]
  intro i K
  change PA.Proof (allRankAndP.eval ⟪i,K⟫) (openRankAndCodeP.eval ⟪i,K⟫)
  rw [openRankAndCodeP_exact]
  exact (proof_empty _ _).mp (allRankAndP_checked i K)

end
end PropSnd.NumeralRule.NativeJointTerminal

