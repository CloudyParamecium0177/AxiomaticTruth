import PropSnd.NumeralRule.NativeRankOuterClosurePR
import PropSnd.NumeralRule.PositiveHistoryD2OpenZero

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeOpen PositiveHistory
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4800
set_option maxHeartbeats 350000
attribute [local irreducible] rankOuterClosureP rankOuterSequentP openRankAndBody d3RankPred openVectorAndGraph openSentGuard
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev TT (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V:=V) (L:=ℒₒᵣ)

def openRankCaseSequent (i K : V) : V :=
  let p : TT V := &'0
  let q : TT V := &'1
  let r : TT V := &'2
  let J := openVectorAndGraph r p q
  let sP := openSentGuard p
  let sQ := openSentGuard q
  let A := d3RankPred i K p
  let B := d3RankPred i K q
  let C := d3RankPred i K r
  insert C.val (insert (neg ℒₒᵣ B.val) (insert (neg ℒₒᵣ A.val)
    (insert (neg ℒₒᵣ sQ.val) (insert (neg ℒₒᵣ sP.val) ({neg ℒₒᵣ J.val}:V)))))

theorem openRankCaseSequent_checked (i K : V) :
    rankOuterSequentP.eval (openRankAnd i K).val = openRankCaseSequent i K :=
  rankOuterSequentP_exact _ (openRankAndBody_shift i K) _ _ _ _ _ _ (openRankAndBody_instance i K (&'0) (&'1) (&'2))

/-- In particular, at the successor i+1 this uses an actual checked derivation
of the original six-formula sequent. No proof is recovered from existence. -/
theorem jointRankOuter_checked (i K d : V)
    (hd : PA.DerivationOf d (openRankCaseSequent i K)) :
    Proof 0 (rankOuterClosureP.eval ⟪(openRankAnd i K).val,d⟫) (openRankAnd i K).val := by
  unfold openRankAnd
  unfold openRankCaseSequent at hd
  have h := rankOuterClosureP_checked (openRankAndBody i K) (openRankAndBody_shift i K)
    (openVectorAndGraph (&'2) (&'0) (&'1)) (openSentGuard (&'0)) (openSentGuard (&'1))
    (d3RankPred i K (&'0)) (d3RankPred i K (&'1)) (d3RankPred i K (&'2)) d
    (openRankAndBody_instance i K (&'0) (&'1) (&'2)) hd
  exact h

end
end PropSnd.NumeralRule.NativeJointTerminal
