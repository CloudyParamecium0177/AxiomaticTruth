import PropSnd.NumeralRule.NativeJointPayloadPR
import PropSnd.NumeralRule.NativeJointTerminalCtxPR

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram NativeFixedNormalize NativeOpenRankMono
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3800
set_option maxHeartbeats 500000
attribute [local irreducible] jointTerminalStateP terminalJoinCtxP JointChart.payloadP JointChart.kP
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) := Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev T (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V:=V) (L:=ℒₒᵣ)
open PositiveHistory WitnessVectorBase NativeInheritedArithmetic JointChart

/-- Compute the literal graph and the terminal-witness matrix from a
specialization of the six-argument arithmetic theorem. -/
def terminalChartP : Program :=
  let K := atP 0
  let p := atP 1
  let q := atP 2
  let r := atP 3
  let m := atP 4
  let n := tl 5
  let y := Program.snd (.call jointTerminalStateP (.pair n (.pair m (.pair r (.pair q (.pair p (.call kP K)))))))
  let rest := fun x => Program.call rP x
  .pair (.call antP y) (.call sndP (rest (rest (rest y))))

theorem terminalChartP_exact (K : V) (p q r m n : T V) :
    terminalChartP.eval ⟪K,p.val,q.val,r.val,m.val,n.val⟫ =
      ⟪(openVectorAndGraph r p q).val,(openJointTerminalBody (SNum K) r m n).val⟫ := by
  have h := (jointTerminalStateP_checked (SNum K) p q r m n).1
  simp only [terminalChartP,atP,tl,Program.eval_pair,Program.eval_call,Program.eval_snd,
    Program.eval_fst,Program.eval_arg,pi₁_pair,pi₂_pair,kP_exact]
  rw [h]
  simp only [jointTarget,antP_imp,rP_imp,openJointTerminal,sndP_ex]

def terminalAtP : Program :=
  let i := atP 0
  let S := atP 1
  let K := atP 2
  let p := atP 3
  let q := atP 4
  let r := atP 5
  let m := atP 6
  let n := tl 7
  let g := Program.fst (.call terminalChartP (tl 2))
  let pay := fun a b => Program.call payloadP (.pair i (.pair K (.pair a b)))
  .fst (.call terminalJoinCtxP (.pair S (.pair (.call kP K) (.pair p (.pair q (.pair r
    (.pair m (.pair n (.pair g (.pair (pay p m) (pay q n)))))))))))

attribute [local irreducible] terminalChartP in
theorem terminalAtP_checked (i K : V) (p q r m n : T V) (S : V)
    (hS : IsFormulaSet ℒₒᵣ S)
    (hg : neg ℒₒᵣ (openVectorAndGraph r p q).val ∈ S)
    (hp : neg ℒₒᵣ (openTerminalAt (SNum K) p m ⋏ (∀' d3RangeQueryBody i K m) : F V 0).val ∈ S)
    (hq : neg ℒₒᵣ (openTerminalAt (SNum K) q n ⋏ (∀' d3RangeQueryBody i K n) : F V 0).val ∈ S) :
    PA.DerivationOf (terminalAtP.eval ⟪i,S,K,p.val,q.val,r.val,m.val,n.val⟫)
      (insert (openJointTerminal (SNum K) r m n).val S) := by
  simp only [terminalAtP,atP,tl,Program.eval_pair,Program.eval_call,Program.eval_snd,
    Program.eval_fst,Program.eval_arg,pi₁_pair,pi₂_pair,kP_exact,terminalChartP_exact,payloadP_exact]
  exact (terminalJoinCtxP_checked (SNum K) p q r m n (∀' d3RangeQueryBody i K m)
    (∀' d3RangeQueryBody i K n) S hS hg hp hq).2

end
end PropSnd.NumeralRule.NativeJointTerminal

