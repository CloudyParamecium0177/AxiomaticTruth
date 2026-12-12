import PropSnd.NumeralRule.NativeNegPR
import PropSnd.NumeralRule.FinitePAProofEmpty

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private def nodeP (s : Program) (tag : Nat) (u : Program) : Program :=
  .plus (.pair s (.pair (.constant tag) u)) .one

/-- A right-associated witness payload is projected without changing
its context or re-proving the calculation recorded in that payload. -/
def nativeJointProjectP (right : Bool) : Program :=
  let S := Program.fst .arg
  let a := Program.fst (.snd .arg)
  let b := Program.fst (.snd (.snd .arg))
  let d := Program.snd (.snd (.snd .arg))
  let A := Program.plus (.pair (.constant 4) (.pair a b)) .one
  let na := .call nativeNegProgram a
  let nb := .call nativeNegProgram b
  let nA := .plus (.pair (.constant 5) (.pair na nb)) .one
  let W := .ins nA S
  let w := nodeP (.ins na (.ins nb W)) 0 (if right then b else a)
  let r := nodeP W 3 (.pair na (.pair nb w))
  nodeP S 8 (.pair A (.pair d r))

theorem nativeJointProjectP_primrec (right : Bool) : Primrec (Native.run (nativeJointProjectP right)) :=
  Native.run_primrec _

attribute [local irreducible] nativeNegProgram in
theorem nativeJointProjectP_checked (right : Bool) {S a b d : V}
    (hS : IsFormulaSet ℒₒᵣ S) (ha : IsFormula ℒₒᵣ a) (hb : IsFormula ℒₒᵣ b)
    (hM : (if right then b else a) ∈ S)
    (hD : PA.DerivationOf d (insert (a ^⋏ b) S)) :
    PA.DerivationOf ((nativeJointProjectP right).eval ⟪S,a,b,d⟫) S := by
  let A := a ^⋏ b
  let na := neg ℒₒᵣ a
  let nb := neg ℒₒᵣ b
  let nA := na ^⋎ nb
  let W := insert nA S
  let R := insert na (insert nb W)
  let p := if right then b else a
  let w := axL R p
  let r := orIntro W na nb w
  have hNA : IsFormula ℒₒᵣ nA := by simp [nA,na,nb,ha,hb]
  have hW : IsFormulaSet ℒₒᵣ W := by simp [W,hNA,hS]
  have hR : IsFormulaSet ℒₒᵣ R := by simp [R,na,nb,ha,hb,hW]
  have hMem : p ∈ S := hM
  have hp : p ∈ R := by simp [R,W,hMem]
  have hn : neg ℒₒᵣ p ∈ R := by cases right <;> simp [p,R,na,nb]
  have hw : PA.DerivationOf w R := ⟨by simp [w],Theory.Derivation.axL hR hp hn⟩
  have hr : PA.DerivationOf r W := ⟨by simp [r],Theory.Derivation.orIntro (by simp [W,nA]) hw⟩
  have en : neg ℒₒᵣ A = nA := neg_and ha.isUFormula hb.isUFormula
  have hr' : PA.DerivationOf r (insert (neg ℒₒᵣ A) S) := by rw [en]; exact hr
  have ena : nativeNegProgram.eval a = na := nativeNegCode_exact ha.isUFormula
  have enb : nativeNegProgram.eval b = nb := nativeNegCode_exact hb.isUFormula
  have e : (nativeJointProjectP right).eval ⟪S,a,b,d⟫ = cutRule S A d r := by
    cases right <;>
      simp [nativeJointProjectP,nodeP,p,ena,enb,A,na,nb,nA,W,R,w,r,qqAnd,qqOr,axL,orIntro,cutRule]
  rw [e]
  exact ⟨by simp,Theory.Derivation.cutRule hD hr'⟩

end
end PropSnd.NumeralRule.NativeJointTerminal
