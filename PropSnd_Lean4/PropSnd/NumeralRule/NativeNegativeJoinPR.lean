import PropSnd.NumeralRule.NativeNegativeFirstBranchPR
import PropSnd.NumeralRule.NativeContextMPPR
import PropSnd.NumeralRule.NativeJointChartPR

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeContextMPPR
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)

open private impUse from PropSnd.NumeralRule.NativeStepTerminalCompose
open JointChart NamedEncode

private def forkUse : Program :=
  impUse (.fst .arg) (.fst (.snd .arg)) (.fst (.snd (.snd .arg))) (.snd (.snd (.snd .arg)))

/-- Compute a → d from a → b, a → c, b → c → d. -/
def jointImplyP : Program :=
  let a := atP 0
  let b := atP 1
  let c := atP 2
  let d := atP 3
  let l := atP 4
  let r := atP 5
  let h := tl 6
  let i := Program.plus (.pair (.constant 5) (.pair (.call nativeNegProgram c) d)) .one
  let u := Program.call composeImpProgram (.pair a (.pair b (.pair i (.pair l h))))
  let na := Program.call nativeNegProgram a
  let s := Program.ins na (.ins d .zero)
  let apply := fun t e => Program.call forkUse (.pair (.ins t s) (.pair a (.pair t e)))
  let z := Program.call contextMPP (.pair c (.pair d (.pair s (.pair (apply i u) (apply c r)))))
  NativeLow.finishP na d z

theorem jointImplyP_primrec : Primrec (Native.run jointImplyP) := Native.run_primrec _

attribute [local irreducible] composeImpProgram contextMPP nativeNegProgram in
theorem jointImplyP_checked {a b c d l r h : V}
    (ha : IsFormula ℒₒᵣ a) (hb : IsFormula ℒₒᵣ b)
    (hc : IsFormula ℒₒᵣ c) (hd : IsFormula ℒₒᵣ d)
    (hl : Proof 0 l (neg ℒₒᵣ a ^⋎ b)) (hr : Proof 0 r (neg ℒₒᵣ a ^⋎ c))
    (hh : Proof 0 h (neg ℒₒᵣ b ^⋎ neg ℒₒᵣ c ^⋎ d)) :
    Proof 0 (jointImplyP.eval ⟪a,b,c,d,l,r,h⟫) (neg ℒₒᵣ a ^⋎ d) := by
  let I := neg ℒₒᵣ c ^⋎ d
  let S := insert (neg ℒₒᵣ a) (insert d (∅:V))
  let u := composeImpCode a b I l h
  let L := forkUse.eval ⟪insert I S,a,I,u⟫
  let R := forkUse.eval ⟪insert c S,a,c,r⟫
  have hS : IsFormulaSet ℒₒᵣ S := by simp [S,ha,hd]
  have hI : IsFormula ℒₒᵣ I := by simp [I,hc,hd]
  have hU : Proof 0 u (neg ℒₒᵣ a ^⋎ I) := composeImpCode_ok ha hb hI hl hh
  have hL := impUse_ok (s:=insert I S) (by simp [hS,hI]) ha hI (by simp [S]) (by simp) hU
  have hR := impUse_ok (s:=insert c S) (by simp [hS,hc]) ha hc (by simp [S]) (by simp) hr
  have hz : PA.DerivationOf (contextMPP.eval ⟪c,d,S,L,R⟫) S :=
    contextMPP_checked hc hd hS (by simp [S]) ((derivation_empty _).mp hL.2)
      (by rw [show fstIdx L = insert I S from hL.1]) ((derivation_empty _).mp hR.2) (by rw [show fstIdx R = insert c S from hR.1])
  have eo := NativeLow.finish_code ha.neg hd hz
  have ea : nativeNegProgram.eval a = neg ℒₒᵣ a := nativeNegCode_exact ha.isUFormula
  have ec : nativeNegProgram.eval c = neg ℒₒᵣ c := nativeNegCode_exact hc.isUFormula
  have e : jointImplyP.eval ⟪a,b,c,d,l,r,h⟫ =
      NativeLow.finish (neg ℒₒᵣ a) d (contextMPP.eval ⟪c,d,S,L,R⟫) := by
    simp [jointImplyP,atP,tl,ea,ec,S,I,u,L,R,composeImpCode,qqOr,emptyset_def]
  rw [e,proof_empty]
  exact eo

def namedJointImplyP : Program :=
  let f := fun n => Program.call encodeFormulaP (atP n)
  .call jointImplyP (.pair (f 0) (.pair (f 1) (.pair (f 2) (.pair (f 3) (tl 4)))))

attribute [local irreducible] jointImplyP in
theorem namedJointImplyP_checked {a b c d l r h : V}
    (hl : Proof 0 l (encodeFormula (Code.imp a b))) (hr : Proof 0 r (encodeFormula (Code.imp a c)))
    (hh : Proof 0 h (encodeFormula (Code.imp b (Code.imp c d)))) :
    Proof 0 (namedJointImplyP.eval ⟪a,b,c,d,l,r,h⟫) (encodeFormula (Code.imp a d)) := by
  have hn (p q : V) : encodeFormula (Code.imp p q) =
      neg ℒₒᵣ (encodeFormula p) ^⋎ encodeFormula q := by
    rw [encode_imp,(encode_signed _).2.2]
  rw [hn] at hl hr ⊢
  rw [hn,hn] at hh
  simpa [namedJointImplyP,atP,tl,encodeFormulaP_exact] using
    jointImplyP_checked (encode_signed a).1 (encode_signed b).1
      (encode_signed c).1 (encode_signed d).1 hl hr hh

end
end PropSnd.NumeralRule.NativeJointTerminal

