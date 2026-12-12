import PropSnd.NumeralRule.NativeLiteralJointGraphPR
import PropSnd.NumeralRule.NativeJointRankAllPR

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

open NativeProofNumeralSpecialize hiding SNum
open PropSnd.Arithmetic.Code (interp_conj)
open private useMP_checked useMP_next from PropSnd.NumeralRule.NativeLiteralAdjoinProof

/-- The graph premise of rank conjunction is always discharged by a native
computation on the actual p,q. Only the sentence and rank premises remain. -/
def literalRankAndP : Program :=
  let i := atP 0
  let K := atP 1
  let p := atP 2
  let q := tl 3
  let x := Program.pair i K
  let st := Program.pair (.call allRankAndP x) (.call openRankAndCodeP x)
  let num := fun t => Program.call kP t
  let u := Program.call rankAndUseStateP (.pair st (.pair (num p) (.pair (num q) (num (.conj p q)))))
  .call mpState (.pair u (.call jointLiteralProofP (tl 2)))

def literalRankAndTarget (i K p q : V) : F V 0 :=
  openSentGuard (SNum p) ➝ openSentGuard (SNum q) ➝
    d3RankPred i K (SNum p) ➝ d3RankPred i K (SNum q) ➝ d3RankPred i K (SNum (Code.and p q))

theorem literalRankAndP_primrec : Primrec (Native.run literalRankAndP) := Native.run_primrec _

attribute [local irreducible] rankAndUseStateP jointLiteralStateP mpState allRankAndP openRankAndCodeP in
theorem literalRankAndP_checked (i K p q : V) :
    let a := literalRankAndP.eval ⟪i,K,p,q⟫
    Proof 0 (π₁ a) (literalRankAndTarget i K p q).val ∧
      π₂ a = (literalRankAndTarget i K p q).val := by
  intro a
  let z := Code.and p q
  let u := rankAndUseStateP.eval ⟪⟪allRankAndP.eval ⟪i,K⟫,(openRankAnd i K).val⟫,
    (SNum p).val,(SNum q).val,(SNum z).val⟫
  have h := rankAndUseStateP_checked i K (SNum p) (SNum q) (SNum z) (allRankAndP_checked i K)
  have h₁ : π₂ u = (jointLiteralTarget p q ➝ literalRankAndTarget i K p q).val :=
    h.1.trans (congrArg (fun f : F V 0 => f.val)
      (openRankAndBody_instance i K (SNum p) (SNum q) (SNum z)))
  have e : a = mpState.eval ⟪u,π₁ (jointLiteralStateP.eval ⟪p,q⟫)⟫ := by
    simp only [a,literalRankAndP,atP,tl,Program.eval_pair,Program.eval_call,Program.eval_snd,
      Program.eval_fst,Program.eval_arg,pi₁_pair,pi₂_pair,kP_exact,openRankAndCodeP_exact,
      interp_conj,jointLiteralProofP,u,z]
  rw [e]
  exact useMP_checked h.2 h₁ (jointLiteralStateP_checked p q).1

/-- On top of the unconditional graph discharge, apply the sentence
certificate codes. No hypothesis about the actual rank predicates is used. -/
def sentRankAndP : Program :=
  let t := Program.call literalRankAndP (.fst .arg)
  let dp := Program.fst (.snd .arg)
  let dq := Program.snd (.snd .arg)
  .call mpState (.pair (.call mpState (.pair t dp)) dq)

attribute [local irreducible] literalRankAndP mpState
theorem sentRankAndP_checked (i K p q dp dq : V)
    (hp : Proof 0 dp (openSentGuard (SNum p)).val)
    (hq : Proof 0 dq (openSentGuard (SNum q)).val) :
    let a := sentRankAndP.eval ⟪⟪i,K,p,q⟫,dp,dq⟫
    let f := d3RankPred i K (SNum p) ➝ d3RankPred i K (SNum q) ➝ d3RankPred i K (SNum (Code.and p q))
    Proof 0 (π₁ a) f.val ∧ π₂ a = f.val := by
  intro a f
  have h := literalRankAndP_checked i K p q
  simp only [a,sentRankAndP,Program.eval_pair,Program.eval_call,Program.eval_fst,
    Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair]
  exact useMP_next (useMP_next (p:=openSentGuard (SNum p)) (q:=openSentGuard (SNum q) ➝ f) h hp) hq

end
end PropSnd.NumeralRule.NativeJointTerminal

