import PropSnd.NumeralRule.NativeJointThreeScopesPR
import PropSnd.NumeralRule.NativeJointRankOuterPA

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

attribute [local irreducible] rankOuterSequentP successorRankTargetP jointThreeP promoteFreshCtxP rankAtP freshAtP
  d3RankPred d3FreshBranch openVectorAndGraph openSentGuard rankOuterClosureP
/-- Exact six-formula sequent, on input ⟪⟪i,K⟫,d⟫.  In particular no
witness or formula chart may be supplied by the caller. -/
def jointCaseP : Program :=
  let x := Program.fst .arg
  let i := Program.fst x
  let K := Program.snd x
  let d := Program.snd .arg
  let S := Program.call rankOuterSequentP (.call successorRankTargetP x)
  let v := Program.pair i (.pair K (vP 2))
  let a := Program.call rankAtP v
  let f := Program.call freshAtP v
  let U := Program.ins f S
  let e := Program.call jointThreeP (.pair i (.pair K (.pair U (.pair (vP 0) (.pair (vP 1) (.pair (vP 2) d))))))
  .call promoteFreshCtxP (.pair S (.pair a (.pair f e)))

theorem jointCaseP_primrec : Primrec (Native.run jointCaseP) := Native.run_primrec _

theorem jointCaseP_checked (i K d : V) (hd : Proof 0 d (openRankAnd i K).val) :
    PA.DerivationOf (jointCaseP.eval ⟪⟪i,K⟫,d⟫) (openRankCaseSequent (i+1) K) := by
  let S := openRankCaseSequent (i+1) K
  let p : T V := &'0
  let q : T V := &'1
  let r : T V := &'2
  let A := d3RankPred i K r
  let F₀ := d3FreshBranch i K r
  let U := insert F₀.val S
  have hS : IsFormulaSet ℒₒᵣ S := by simp [S,openRankCaseSequent]
  have hU : IsFormulaSet ℒₒᵣ U := by simp [U,hS]
  have hr : A.val ^⋎ F₀.val ∈ S := by
    change (d3RankPred i K r ⋎ d3FreshBranch i K r : F V 0).val ∈ S
    rw [←d3RankPred_succ]
    simp [S,openRankCaseSequent,r]
  have h := jointThreeP_checked i K p q r U d hU (by simp [U,F₀])
    (by simp [U,S,openRankCaseSequent,r,p,q]) (by simp [U,S,openRankCaseSequent,p])
    (by simp [U,S,openRankCaseSequent,q]) (by simp [U,S,openRankCaseSequent,p])
    (by simp [U,S,openRankCaseSequent,q]) hd
  have z := promoteFreshCtxP_checked hS A.isSemiformula_zero F₀.isSemiformula_zero hr h
  have e : (vP 2).eval ⟪⟪i,K⟫,d⟫ = r.val := by
    simpa [r] using vP_exact 2 (⟪⟪i,K⟫,d⟫ : V)
  simp only [jointCaseP,Program.eval_pair,Program.eval_call,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,Program.eval_ins,pi₁_pair,pi₂_pair,successorRankTargetP_exact,
    openRankCaseSequent_checked,e,vP_exact 0,vP_exact 1,Nat.cast_one,Nat.cast_zero,rankAtP_exact,freshAtP_exact]
  exact z

/-- The same single proof code d accepted by the predecessor checker is
used all the way down to the inner two-witness query. -/
def rankSuccessorP : Program :=
  .call successorRankOuterP (.pair (.fst .arg) jointCaseP)

theorem rankSuccessorP_primrec : Primrec (Native.run rankSuccessorP) := Native.run_primrec _

attribute [local irreducible] jointCaseP in
theorem rankSuccessorP_checked (i K d : V) (hd : Proof 0 d (openRankAnd i K).val) :
    Proof 0 (rankSuccessorP.eval ⟪⟪i,K⟫,d⟫) (openRankAnd (i+1) K).val := by
  simp only [rankSuccessorP,successorRankOuterP,Program.eval_call,Program.eval_pair,
    Program.eval_fst,Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair,successorRankTargetP_exact]
  exact jointRankOuter_checked (i+1) K (jointCaseP.eval ⟪⟪i,K⟫,d⟫) (jointCaseP_checked i K d hd)

end
end PropSnd.NumeralRule.NativeJointTerminal

