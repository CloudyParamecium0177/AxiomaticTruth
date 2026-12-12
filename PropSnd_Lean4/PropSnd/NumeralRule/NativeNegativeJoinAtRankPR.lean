import PropSnd.NumeralRule.NativeNegativeJoinPR
import PropSnd.NumeralRule.NativeRankAndAbsolutePR
import PropSnd.NumeralRule.NamedFormulaInstantiate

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

open NamedEncode PropSnd.Arithmetic.Code

theorem absoluteRankAnd_named (i K p q : V) (hp : Sent p) (hq : Sent q) :
    Proof 0 (absoluteRankAndProofP.eval ⟪i,K,p,q⟫)
      (encodeFormula (Code.imp (Internal.atCode vectorNamedProvability i K p)
        (Code.imp (Internal.atCode vectorNamedProvability i K q)
          (Internal.atCode vectorNamedProvability i K (Code.and p q))))) := by
  have ex (a : V) : (d3RankPred i K (SNum a)).val =
      encodeFormula (Internal.atCode vectorNamedProvability i K a) :=
    instantiate_encodeFormula 0 a (Internal.template vectorNamedProvability i K)
  simpa only [absoluteRankAnd,Bootstrapping.Semiformula.imp_def,Bootstrapping.Semiformula.val_or,
    Bootstrapping.Semiformula.val_neg,ex,encode_imp,(encode_signed _).2.2] using
    (absoluteRankAndP_checked i K p q hp hq).1

/-- The split negative step requires two actual conditional proofs with one
common antecedent. Neither formula of the pair needs to be standard. -/
def namedRankJoinP : Program :=
  let i := atP 0
  let K := atP 1
  let p := atP 2
  let q := atP 3
  let a := atP 4
  let l := atP 5
  let r := tl 6
  let rank := fun u => Program.call (Internal.atProgram vectorNamedProvability)
    (.pair i (.pair K u))
  let h := Program.call absoluteRankAndProofP (.pair i (.pair K (.pair p q)))
  .call namedJointImplyP (.pair a (.pair (rank p) (.pair (rank q)
    (.pair (rank (.conj p q)) (.pair l (.pair r h))))))

theorem namedRankJoinP_primrec : Primrec (Native.run namedRankJoinP) := Native.run_primrec _

attribute [local irreducible] namedJointImplyP absoluteRankAndProofP Internal.atProgram in
theorem namedRankJoinP_checked (i K p q a l r : V) (hp : Sent p) (hq : Sent q)
    (hl : Proof 0 l (encodeFormula (Code.imp a (Internal.atCode vectorNamedProvability i K p))))
    (hr : Proof 0 r (encodeFormula (Code.imp a (Internal.atCode vectorNamedProvability i K q)))) :
    Proof 0 (namedRankJoinP.eval ⟪i,K,p,q,a,l,r⟫)
      (encodeFormula (Code.imp a (Internal.atCode vectorNamedProvability i K (Code.and p q)))) := by
  simp only [namedRankJoinP,atP,tl,Program.eval_call,Program.eval_pair,Program.eval_fst,
    Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair,Internal.eval_atProgram,interp_conj]
  exact namedJointImplyP_checked hl hr (absoluteRankAnd_named i K p q hp hq)

end
end PropSnd.NumeralRule.NativeJointTerminal

