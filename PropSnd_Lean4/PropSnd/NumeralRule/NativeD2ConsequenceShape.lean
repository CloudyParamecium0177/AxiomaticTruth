import PropSnd.NumeralRule.NativeD2Zero
import PropSnd.NumeralRule.NativeOpenRankMonoPR
import PropSnd.NumeralRule.NativeFreshPostcomposePR

namespace PropSnd.NumeralRule.NativeD2Literal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open NativeDeductive (Form F Valid Plan seqP seq stack discharge discharge_ok seqP_ok)
open NamedEncode WitnessVectorBase
open NativeProofNumeralSpecialize (SNum)

open PositiveHistory NativeFreshArithmetic NativeOpenRankMono
open private openQuery from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof
private def partsP (x : Program) : Program := .snd (.minus x .one)
private def disjP (x y : Program) : Program := .plus (.pair (.constant 5) (.pair x y)) .one

/-- Rank application at an arbitrary native term; [K] remains the old
literal vector parameter. -/
def rankP : Program :=
  let i := Program.fst .arg
  let K := Program.fst (.snd .arg)
  let p := Program.snd (.snd .arg)
  .call substs1P (.pair p (.call (rankMatrixP vectorNamedProvability) (.pair i K)))

attribute [local irreducible] substs1P rankMatrixP in
theorem rankP_exact (i K : V) (p : Tm V) :
    rankP.eval ⟪i,K,p.val⟫ = (R i K p).val := by
  let A := rankMatrix vectorNamedProvability i K
  have ht : IsTerm ℒₒᵣ p.val := by simp
  have hm : IsSemiformula ℒₒᵣ 1 A.val := by exact_mod_cast A.isSemiformula
  simp only [rankP,Program.eval_call,Program.eval_fst,Program.eval_snd,Program.eval_pair,Program.eval_arg,
    pi₁_pair,pi₂_pair,rankMatrixP_eval]
  exact substs1P_exact ht hm

/-- The common premise is read off the actual successor clause. -/
def queryP : Program :=
  let i := Program.fst .arg
  let x := Program.call rankP (.pair (.plus i .one) (.snd .arg))
  .snd (partsP (partsP (.snd (partsP x))))

attribute [local irreducible] rankP in
theorem queryP_exact (i K : V) (p : Tm V) :
    queryP.eval ⟪i,K,p.val⟫ = (openQuery (Internal.template vectorNamedProvability i K)).val := by
  have he : R (i+1) K p = R i K p ⋎ d3FreshBranch i K p := d3RankPred_succ _ _ _
  simp only [queryP,partsP,Program.eval_call,Program.eval_snd,Program.eval_pair,Program.eval_fst,
    Program.eval_arg,Program.eval_plus,Program.eval_one,Program.eval_minus,pi₁_pair,pi₂_pair,
    rankP_exact,he,d3FreshBranch,d3FreshBody,Bootstrapping.Semiformula.val_or,
    Bootstrapping.Semiformula.val_ex,Bootstrapping.Semiformula.val_and,qqOr,qqEx,qqAnd,
    add_tsub_cancel_right]

def liftTargetP : Program :=
  let i := Program.fst .arg
  let k := Program.snd .arg
  let K := Program.fst k
  let p := Program.fst (.snd k)
  let q := Program.fst (.snd (.snd k))
  let gp := Program.fst (partsP (.snd (.call zeroState k)))
  let r := fun t => Program.call rankP (.pair i (.pair K t))
  disjP gp (disjP (.call nativeNegProgram (r p)) (r q))

attribute [local irreducible] zeroState rankP nativeNegProgram in
theorem liftTargetP_exact (i K : V) (p q a : Tm V) :
    liftTargetP.eval ⟪i,K,p.val,q.val,a.val⟫ = (liftTarget i K p q a).val := by
  have en : nativeNegProgram.eval (R i K p).val = neg ℒₒᵣ (R i K p).val :=
    nativeNegCode_exact (R i K p).isSemiformula.isUFormula
  simp only [liftTargetP,partsP,disjP,Program.eval_call,Program.eval_snd,Program.eval_pair,Program.eval_fst,
    Program.eval_arg,Program.eval_plus,Program.eval_one,Program.eval_minus,Program.eval_constant,
    pi₁_pair,pi₂_pair,rankP_exact,en,(zeroState_checked K p q a).2]
  simp only [liftTarget,Bootstrapping.Semiformula.imp_def,Bootstrapping.Semiformula.val_or,
    Bootstrapping.Semiformula.val_neg,qqOr,add_tsub_cancel_right,pi₁_pair,pi₂_pair,Nat.cast_ofNat]

def freshState : Program :=
  let i := Program.fst .arg
  let k := Program.snd .arg
  let K := Program.fst k
  let p := Program.fst (.snd k)
  let q := Program.fst (.snd (.snd k))
  let a := Program.snd (.snd (.snd k))
  let u := Program.call queryP (.pair i (.pair K p))
  let t := Program.pair (numP K) (.pair p (.pair q (.pair a u)))
  .pair (.call freshPostcomposeP t) (.call freshPostcomposeTargetP t)

def freshTarget (i K : V) (p q a : Tm V) : Form V :=
  G K p q a ➝ d3FreshBranch i K p ➝ d3FreshBranch i K q

attribute [local irreducible] queryP numP freshPostcomposeP freshPostcomposeTargetP in
theorem freshState_checked (i K : V) (p q a : Tm V) :
    let z := freshState.eval ⟪i,K,p.val,q.val,a.val⟫
    Proof 0 (π₁ z) (freshTarget i K p q a).val ∧ π₂ z = (freshTarget i K p q a).val := by
  let M := openQuery (Internal.template vectorNamedProvability i K)
  simp only [freshState,Program.eval_call,Program.eval_fst,Program.eval_snd,Program.eval_pair,Program.eval_arg,
    pi₁_pair,pi₂_pair,numP_eval,queryP_exact]
  exact ⟨(proof_empty _ _).mpr (freshPostcomposeP_checked (SNum K) p q a M),
    freshPostcomposeTargetP_exact (SNum K) p q a M⟩

end
end PropSnd.NumeralRule.NativeD2Literal

