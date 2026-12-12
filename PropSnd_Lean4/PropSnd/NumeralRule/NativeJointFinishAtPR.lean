import PropSnd.NumeralRule.NativeJointRangeAtPR
import PropSnd.NumeralRule.NativeFinishJointAfterRangePR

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

attribute [local irreducible] rangeAtP finishJointAfterRangeP queryP payloadP freshBodyP nativeNegProgram
/-- The joint existential scope. At this point the only supplied proof
is still d, and the entire range, terminal and witness part runs here. -/
def finishAtP : Program :=
  let i := atP 0
  let K := atP 1
  let S := atP 2
  let p := atP 3
  let q := atP 4
  let r := atP 5
  let m := atP 6
  let n := atP 7
  let s := atP 8
  let W := atP 9
  let d := tl 10
  let pay := fun a b => Program.call payloadP (.pair i (.pair K (.pair a b)))
  let Q := fun a => Program.call queryP (.pair i (.pair K a))
  let M := Program.call freshBodyP (.pair i (.pair K r))
  let U := Program.ins (.call nativeNegProgram (Q m)) (.ins (.call nativeNegProgram (Q n)) S)
  let dQ := Program.call rangeAtP (.pair i (.pair K (.pair U (.pair m (.pair n (.pair s (.pair W d)))))))
  .call finishJointAfterRangeP (.pair S (.pair W (.pair (pay p m) (.pair (pay q n)
    (.pair (Q m) (.pair (Q n) (.pair M (.pair s (.pair (.call lP (pay r s)) (.pair (Q s) dQ))))))))))

theorem finishAtP_primrec : Primrec (Native.run finishAtP) := Native.run_primrec _

theorem finishAtP_checked (i K : V) (p q r m n s : T V) (S d : V)
    (hS : IsFormulaSet ℒₒᵣ S)
    (hF : (d3FreshBranch i K r).val ∈ S)
    (hW : neg ℒₒᵣ (openVectorAndGraph s m n ⋏ openMatrixTest m ⋏ openMatrixTest n ⋏
        openTerminalAt (SNum K) r s : F V 0).val ∈ S)
    (hWp : neg ℒₒᵣ (openTerminalAt (SNum K) p m ⋏
        (∀' d3RangeQueryBody i K m) : F V 0).val ∈ S)
    (hWq : neg ℒₒᵣ (openTerminalAt (SNum K) q n ⋏
        (∀' d3RangeQueryBody i K n) : F V 0).val ∈ S)
    (hd : Proof 0 d (openRankAnd i K).val) :
    let W := openVectorAndGraph s m n ⋏ openMatrixTest m ⋏ openMatrixTest n ⋏ openTerminalAt (SNum K) r s
    PA.DerivationOf (finishAtP.eval ⟪i,K,S,p.val,q.val,r.val,m.val,n.val,s.val,W.val,d⟫) S := by
  intro W
  let Qm : F V 0 := ∀' d3RangeQueryBody i K m
  let Qn : F V 0 := ∀' d3RangeQueryBody i K n
  let U := insert (neg ℒₒᵣ Qm.val) (insert (neg ℒₒᵣ Qn.val) S)
  have hU : IsFormulaSet ℒₒᵣ U := by simp [U,hS]
  have hw : neg ℒₒᵣ W.val ∈ U := by
    change neg ℒₒᵣ W.val ∈ S at hW
    simp [U,hW]
  have hm : neg ℒₒᵣ Qm.val ∈ U := by simp [U]
  have hn : neg ℒₒᵣ Qn.val ∈ U := by simp [U]
  have hQ := rangeAtP_checked i K m n s (openTerminalAt (SNum K) r s) U d hU hw hm hn hd
  simp only [finishAtP,atP,tl,Program.eval_pair,Program.eval_call,Program.eval_snd,
    Program.eval_fst,Program.eval_arg,Program.eval_ins,pi₁_pair,pi₂_pair,queryP_exact,negP,
    payloadP_exact,freshBodyP_exact,lP_and]
  exact finishJointAfterRangeP_checked i K p q r m n s S _ hS hF hW hWp hWq hQ

end
end PropSnd.NumeralRule.NativeJointTerminal

