import PropSnd.NumeralRule.NativeJointChartPR
import PropSnd.NumeralRule.NativeInheritedFreshPR
import PropSnd.NumeralRule.NativeVacuousTerminalPR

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

namespace JointChart
/-- Literal arithmetic and rank inputs for both sides, including arbitrary
free names. The matrix is recovered from the right-hand existential of the
successor code, not supplied as an independently chosen chart. -/
def rankAtP : Program :=
  .call substs1P (.pair (tl 2) (.call (rankMatrixP vectorNamedProvability) (.pair (atP 0) (atP 1))))
def freshAtP : Program :=
  .call rP (.call rankAtP (.pair (.plus (atP 0) .one) (tl 1)))
def freshBodyP : Program := .call sndP freshAtP
def payloadP : Program :=
  .call substs1P (.pair (tl 3) (.call freshBodyP (.pair (atP 0) (.pair (atP 1) (atP 2)))))
def queryP : Program :=
  .call rP (.call payloadP (.pair (atP 0) (.pair (atP 1) (.pair (tl 2) (tl 2)))))
def queryBodyP : Program := .call sndP queryP
def sentAtP : Program :=
  .call antP (.snd (.call vacuousTerminalStateP (.pair (.snd .arg) (.call kP (.fst .arg)))))

theorem rankAtP_exact (i K : V) (t : T V) :
    rankAtP.eval ⟪i,K,t.val⟫ = (d3RankPred i K t).val := by
  simp only [rankAtP,atP,tl,Program.eval_call,Program.eval_pair,Program.eval_arg,Program.eval_fst,
    Program.eval_snd,pi₁_pair,pi₂_pair,rankMatrixP_eval,instP_exact]
  rfl

theorem freshAtP_exact (i K : V) (t : T V) :
    freshAtP.eval ⟪i,K,t.val⟫ = (d3FreshBranch i K t).val := by
  simp only [freshAtP,atP,tl,Program.eval_call,Program.eval_pair,Program.eval_arg,Program.eval_fst,
    Program.eval_snd,Program.eval_plus,Program.eval_one,pi₁_pair,pi₂_pair,rankAtP_exact,
    d3RankPred_succ,rP_or]

theorem freshBodyP_exact (i K : V) (t : T V) :
    freshBodyP.eval ⟪i,K,t.val⟫ = (d3FreshBody i K t).val := by
  simp only [freshBodyP,Program.eval_call,freshAtP_exact,d3FreshBranch,sndP_ex]

open private d3FreshBody_instance from PropSnd.NumeralRule.PositiveHistoryD3FreshNative in
theorem payloadP_exact (i K : V) (t m : T V) :
    payloadP.eval ⟪i,K,t.val,m.val⟫ =
      (openTerminalAt (SNum K) t m ⋏ (∀' d3RangeQueryBody i K m) : F V 0).val := by
  simp only [payloadP,atP,tl,Program.eval_call,Program.eval_pair,Program.eval_arg,Program.eval_fst,
    Program.eval_snd,pi₁_pair,pi₂_pair,freshBodyP_exact,instP_exact,d3FreshBody_instance]

theorem queryP_exact (i K : V) (m : T V) :
    queryP.eval ⟪i,K,m.val⟫ = (∀' d3RangeQueryBody i K m : F V 0).val := by
  simp only [queryP,atP,tl,Program.eval_call,Program.eval_pair,Program.eval_arg,Program.eval_fst,
    Program.eval_snd,pi₁_pair,pi₂_pair,payloadP_exact,rP_and]

theorem queryBodyP_exact (i K : V) (m : T V) :
    queryBodyP.eval ⟪i,K,m.val⟫ = (d3RangeQueryBody i K m).val := by
  simp only [queryBodyP,Program.eval_call,queryP_exact,sndP_all]

theorem antecedent_exact (i K : V) (m : T V) :
    antP.eval (d3RangeQueryBody i K m).val = (inheritedRangeAt m).val :=
  antP_imp (inheritedRangeAt m) (rankMatrix vectorNamedProvability i K)

theorem sentAtP_exact (K : V) (t : T V) :
    sentAtP.eval ⟪K,t.val⟫ = (openSentGuard t).val := by
  simp only [sentAtP,Program.eval_call,Program.eval_pair,Program.eval_arg,Program.eval_fst,
    Program.eval_snd,pi₁_pair,pi₂_pair,kP_exact,(vacuousTerminalStateP_checked (SNum K) t).1,antP_imp]

end JointChart

end
end PropSnd.NumeralRule.NativeJointTerminal

