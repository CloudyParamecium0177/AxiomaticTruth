import PropSnd.NumeralRule.NativeRankAndLiteralPR
import PropSnd.NumeralRule.NativeReplaceFormula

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

open NativeReplaceFormula PropSnd.Arithmetic.Code

/-- Literal conjunction of two arbitrary internal sentences at any internal
rank. Inputs are numbers, not a certificate for either sentence. -/
def absoluteRankAndP : Program :=
  .call sentRankAndP (.pair .arg (.pair (.call absoluteSentProof (atP 2))
    (.call absoluteSentProof (tl 3))))

def absoluteRankAndProofP : Program := .fst absoluteRankAndP
def absoluteRankAndTargetP : Program := .snd absoluteRankAndP

def absoluteRankAnd (i K p q : V) : F V 0 :=
  d3RankPred i K (SNum p) ➝ d3RankPred i K (SNum q) ➝ d3RankPred i K (SNum (Code.and p q))

theorem absoluteRankAndProofP_primrec : Primrec (Native.run absoluteRankAndProofP) :=
  Native.run_primrec _

attribute [local irreducible] sentRankAndP absoluteSentProof in
theorem absoluteRankAndP_checked (i K p q : V) (hp : Sent p) (hq : Sent q) :
    Proof 0 (absoluteRankAndProofP.eval ⟪i,K,p,q⟫) (absoluteRankAnd i K p q).val ∧
      absoluteRankAndTargetP.eval ⟪i,K,p,q⟫ = (absoluteRankAnd i K p q).val := by
  simp only [absoluteRankAndProofP,absoluteRankAndTargetP,absoluteRankAndP,atP,tl,
    Program.eval_arg,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
    pi₁_pair,pi₂_pair]
  exact sentRankAndP_checked i K p q _ _ (absoluteSent_checked p hp).1 (absoluteSent_checked q hq).1

def verifyAbsoluteRankAnd : Sentence ℒₒᵣ :=
  “∀ i K p q, !sentenceDef p → !sentenceDef q →
    ∃ v u x d t, !pairDef v p q ∧ !pairDef u K v ∧ !pairDef x i u ∧
      !absoluteRankAndProofP.graph d x ∧ !absoluteRankAndTargetP.graph t x ∧ !PA.proof.sigma d t”

theorem paVerifiesAbsoluteRankAnd : (𝗣𝗔 : ArithmeticTheory) ⊢ verifyAbsoluteRankAnd := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  have e (i K p q : M) (hp : Sent p) (hq : Sent q) :
      PA.Proof (absoluteRankAndProofP.eval ⟪i,K,p,q⟫) (absoluteRankAndTargetP.eval ⟪i,K,p,q⟫) := by
    have h := absoluteRankAndP_checked i K p q hp hq
    rw [h.2]
    exact (proof_empty _ _).mp h.1
  simpa [verifyAbsoluteRankAnd,models_iff,(Program.impl _).spec.iff,
    (Theory.Proof.defined (V:=M) (L:=ℒₒᵣ) (T:=𝗣𝗔)).iff] using e

end
end PropSnd.NumeralRule.NativeJointTerminal

