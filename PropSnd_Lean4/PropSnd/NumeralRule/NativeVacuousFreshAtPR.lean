import PropSnd.NumeralRule.NativeVacuousFreshSplitPR
import PropSnd.NumeralRule.NativeJointInputCtxPR
import PropSnd.NumeralRule.NativeJointPayloadPR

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

/-- From rank, parameter, and a single native term, generate a proof of
the fresh alternative under the sentence and successor-rank guards. -/
def vacuousAtP : Program :=
  let i := atP 0
  let K := atP 1
  let p := tl 2
  let k := Program.call kP K
  let A := Program.call (rankMatrixP vectorNamedProvability) (.pair i K)
  let s := Program.call sentAtP (.pair K p)
  let R := Program.call antP queryBodyP
  let H := Program.plus (.pair (.constant 4) (.pair s rankAtP)) .one
  let W := Program.call payloadP (.pair i (.pair K (.pair p p)))
  .call vacuousFreshSplitP (.pair k (.pair p (.pair freshBodyP (.pair A (.pair s (.pair R
    (.pair rankAtP (.pair H (.pair (.call lP W) queryP)))))))))

theorem vacuousAtP_primrec : Primrec (Native.run vacuousAtP) := Native.run_primrec _

attribute [local irreducible] vacuousFreshSplitP in
theorem vacuousAtP_checked (i K : V) (p : T V) :
    Proof 0 (vacuousAtP.eval ⟪i,K,p.val⟫)
      (openSentGuard p ➝ d3RankPred (i+1) K p ➝ d3FreshBranch i K p : F V 0).val := by
  simp only [vacuousAtP,atP,tl,Program.eval_call,Program.eval_pair,Program.eval_arg,Program.eval_fst,
    Program.eval_snd,Program.eval_plus,Program.eval_one,Program.eval_constant,pi₁_pair,pi₂_pair,
    kP_exact,rankMatrixP_eval,sentAtP_exact,queryBodyP_exact,antecedent_exact,rankAtP_exact,
    payloadP_exact,lP_and,queryP_exact,freshBodyP_exact]
  exact vacuousFreshSplitP_checked i K p

def inputAtP : Program :=
  let S := atP 0
  let i := atP 1
  let K := atP 2
  let p := tl 3
  let s := Program.call sentAtP (.pair K p)
  let a := Program.call rankAtP (.pair (.plus i .one) (.pair K p))
  .call inputFreshCtxP (.pair S (.pair s (.pair a (.pair (.call freshAtP (tl 1)) (.call vacuousAtP (tl 1))))))

theorem inputAtP_checked (i K : V) (p : T V) (S : V) (hS : IsFormulaSet ℒₒᵣ S)
    (hg : neg ℒₒᵣ (openSentGuard p).val ∈ S)
    (ha : neg ℒₒᵣ (d3RankPred (i+1) K p).val ∈ S) :
    PA.DerivationOf (inputAtP.eval ⟪S,i,K,p.val⟫) (insert (d3FreshBranch i K p).val S) := by
  simp only [inputAtP,atP,tl,Program.eval_call,Program.eval_pair,Program.eval_arg,Program.eval_fst,
    Program.eval_snd,Program.eval_plus,Program.eval_one,pi₁_pair,pi₂_pair,sentAtP_exact,
    rankAtP_exact,freshAtP_exact]
  exact inputFreshCtxP_checked hS (openSentGuard p).isSemiformula_zero
    (d3RankPred (i+1) K p).isSemiformula_zero (d3FreshBranch i K p).isSemiformula_zero
    hg ha (vacuousAtP_checked i K p)

end
end PropSnd.NumeralRule.NativeJointTerminal

