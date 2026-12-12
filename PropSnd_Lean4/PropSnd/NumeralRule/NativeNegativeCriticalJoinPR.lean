import PropSnd.NumeralRule.NativeNegativeJoinAtRankPR
import PropSnd.NumeralRule.Interpretation

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram NativeFixedNormalize NativeOpenRankMono
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3800
set_option maxHeartbeats 400000
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) := Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev T (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V:=V) (L:=ℒₒᵣ)
open PositiveHistory WitnessVectorBase NativeInheritedArithmetic JointChart

open NativeStepProgram NamedEncode PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open private body query closedCritical from PropSnd.NumeralRule.Interpretation

private abbrev base := vectorNamedProvability

def criticalTest (i K w : V) : V := body base K w (variableTerm 1) (Internal.template base i K)
def criticalRejection (i K w : V) : V := allQ 1 (Code.neg (criticalTest i K w))

/-- Code of the negative universal component, retaining the literal
name 1, even when the quantified formula has nonstandard length. -/
def criticalRejectionP : Program :=
  let i := atP 0
  let K := atP 1
  let w := tl 2
  let M := qfP 3 ![Program.num K,Program.num w,Program.varTerm .one] (Internal.terminal base)
  let R := qfP 3 ![Program.varTerm .one,Program.varTerm .zero] Internal.inRange
  let F₀ := Program.call (Internal.templateProgram base) (.pair i K)
  .allQ .one (.neg (.conj M (.allQ .zero (.imp R F₀))))

theorem criticalRejectionP_exact (i K w : V) :
    criticalRejectionP.eval ⟪i,K,w⟫ = criticalRejection i K w := by
  have m : (fun j => (![Program.num (atP 1),Program.num (tl 2),Program.varTerm .one] j).eval
      (⟪i,K,w⟫ : V)) = ![num K,num w,variableTerm 1] := by
    funext j; fin_cases j <;> simp [atP,tl]
  have r : (fun j => (![Program.varTerm .one,Program.varTerm .zero] j).eval
      (⟪i,K,w⟫ : V)) = ![variableTerm 1,variableTerm 0] := by
    funext j; fin_cases j <;> simp
  simp only [criticalRejectionP,interp_allQ,interp_neg,interp_conj,interp_imp,eval_qfP,m,r,
    Program.eval_one,Program.eval_zero,Program.eval_call,Program.eval_pair]
  simp only [atP,tl,Program.eval_fst,Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair]
  rfl

theorem criticalRejection_sent (i K w : V) : Sent (criticalRejection i K w) := by
  have hc := Internal.only_critical base K _ (Internal.only_template base K i)
  have hs := sentInstance (sent_all hc) w
  rw [closedCritical] at hs
  exact sent_of_sent_neg hs

/-- Input ⟪i,K,w,d,e⟫: d is the real predecessor STEP proof, e is the
still-required critical universal rejection proof. No antecedent truth
or separately supplied conjunction or sentence checks are used. -/
def negativeCriticalJoinP : Program :=
  let i := atP 0
  let K := atP 1
  let w := atP 2
  let d := atP 3
  let e := tl 4
  let x := Program.pair i (.pair K w)
  let y := Program.pair (.plus i .one) (.pair K w)
  let p := Program.neg (.call (Internal.atProgram base) x)
  let q := Program.call criticalRejectionP x
  let a := Program.neg (.call (Internal.atProgram base) y)
  let l := Program.call (firstNegativeP base) (.pair x d)
  .call namedRankJoinP (.pair (.plus (.plus i .one) .one)
    (.pair K (.pair p (.pair q (.pair a (.pair l e))))))

theorem negativeCriticalJoinP_primrec : Primrec (Native.run negativeCriticalJoinP) :=
  Native.run_primrec _

attribute [local irreducible] criticalRejectionP firstNegativeP namedRankJoinP Internal.atProgram in
theorem negativeCriticalJoinP_checked (i K w d e : V)
    (hd : Proof 0 d ((stepTargetProgram vectorNamedProvability).eval ⟪i,K,w⟫))
    (he : Proof 0 e (encodeFormula (Code.imp (Code.neg (Internal.atCode vectorNamedProvability (i+1) K w))
      (Internal.atCode vectorNamedProvability (i+1+1) K (criticalRejection i K w))))) :
    let T := Code.neg (Internal.atCode vectorNamedProvability (i+1) K w)
    let A := Code.neg (Internal.atCode vectorNamedProvability i K w)
    let C := criticalRejection i K w
    Proof 0 (negativeCriticalJoinP.eval ⟪i,K,w,d,e⟫)
      (encodeFormula (Code.imp T (Internal.atCode vectorNamedProvability (i+1+1) K (Code.and A C)))) := by
  intro T A C
  have hA : Sent A := sentNeg _ (Internal.sent_atCode base i K w)
  have hC : Sent C := criticalRejection_sent i K w
  simp only [negativeCriticalJoinP,atP,tl,Program.eval_call,Program.eval_pair,Program.eval_fst,
    Program.eval_snd,Program.eval_arg,Program.eval_plus,Program.eval_one,pi₁_pair,pi₂_pair,
    Internal.eval_atProgram,interp_neg,criticalRejectionP_exact]
  exact namedRankJoinP_checked (i+1+1) K A C T _ _ hA hC (firstNegativeP_checked base i K w d hd) he

/-- Syntactic bridge needed by final postcomposition, not an equality
of the old named sentence codes themselves. -/
theorem negativeCriticalJoin_encode (i K w : V) :
    let T := Code.neg (Internal.atCode vectorNamedProvability (i+1) K w)
    let A := Code.neg (Internal.atCode vectorNamedProvability i K w)
    let C := criticalRejection i K w
    encodeFormula (Code.and A C) = encodeFormula T := by
  intro T A C
  have eq : Internal.atCode base (i+1) K w =
      Code.or (Internal.atCode base i K w) (exQ 1 (criticalTest i K w)) := by
    unfold Internal.atCode
    rw [Internal.template_succ,sub_or,closedCritical]
    rfl
  change encodeFormula (Code.and A C) = encodeFormula (Code.neg (Internal.atCode base (i+1) K w))
  rw [eq]
  rw [show Code.or (Internal.atCode base i K w) (exQ 1 (criticalTest i K w)) =
    Code.neg (Code.and (Code.neg (Internal.atCode base i K w))
      (Code.neg (exQ 1 (criticalTest i K w)))) from rfl]
  simp [A,C,criticalRejection,Code.exQ,base,encodeFormula,encodeComplement,formulaPair_neg,formulaPair_and]

end
end PropSnd.NumeralRule.NativeJointTerminal

