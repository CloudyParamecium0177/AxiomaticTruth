import PropSnd.NumeralRule.NativeD1OpaqueBox
import PropSnd.NumeralRule.SingleDeductionExactPR

/-! Distribute native modus ponens under one common closed antecedent.
An executable proof transformer for the final two Löb splices. -/
namespace PropSnd.NumeralRule.NativeD1Wire
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Definability NativeFixedNormalize FinitePAProof NativeSeedFour
open NativeOpaqueCircuit (Circuit seedFive seedFive_checked)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 700000
set_option maxRecDepth 3500

open private reindex from PropSnd.NumeralRule.NativeGroundBoxSeed
open private checkedState checkedNext from PropSnd.NumeralRule.NativeSentenceProofFold

open NamedEncode PropSnd.Arithmetic.Code

/-- x, r, a, y and three proofs of x→r, x→a, r→(a→y), respectively.
The syntax inputs and output use the original named language and the
proofs are checked against its native encoding. -/
def distP : Program :=
  let x := Program.fst .arg
  let r := Program.fst (.snd .arg)
  let a := Program.fst (.snd (.snd .arg))
  let y := Program.fst (.snd (.snd (.snd .arg)))
  let u := Program.snd (.snd (.snd (.snd .arg)))
  let d := Program.fst u
  let e := Program.fst (.snd u)
  let f := Program.snd (.snd u)
  let E := fun v => Program.call encodeFormulaP v
  let rD := Program.call reverseDeductionProgram (.pair d (.pair (E x) (E r)))
  let aD := Program.call reverseDeductionProgram (.pair e (.pair (E x) (E a)))
  let ayD := Program.call mpProofProgram (.pair (E r) (.pair (E (.imp a y)) (.pair f rD)))
  let yD := Program.call mpProofProgram (.pair (E a) (.pair (E y) (.pair ayD aD)))
  .call exactDeductionProgram (.pair yD (.pair (E x) (E y)))

theorem distP_primrec : Primrec (Native.run distP) := Native.run_primrec _

attribute [local irreducible] mpProofProgram reverseDeductionProgram exactDeductionProgram encodeFormulaP
theorem distP_checked {x r a y d e f : V} (hx : Sent x)
    (hd : Proof 0 d (encodeFormula (imp x r)))
    (he : Proof 0 e (encodeFormula (imp x a)))
    (hf : Proof 0 f (encodeFormula (imp r (imp a y)))) :
    Proof 0 (distP.eval ⟪x,r,a,y,d,e,f⟫) (encodeFormula (imp x y)) := by
  let E := encodeFormula (V:=V)
  let K := ((0:V) ⁀' E x)
  let rd := reverseDeductionCode (E x) (E r) d
  let ad := reverseDeductionCode (E x) (E a) e
  let ay := mpProofProgram.eval ⟪E r,E (imp a y),f,rd⟫
  let yd := mpProofProgram.eval ⟪E a,E y,ay,ad⟫
  have hz : Seq (0:V) := by simpa only [emptyset_def] using (seq_empty (V:=V))
  rw [encode_imp,(encode_signed x).2.2] at hd he ⊢
  rw [encode_imp,(encode_signed r).2.2] at hf
  have hrd : Proof K rd (E r) := reverseDeductionCode_ok hz (encode_signed x).1 (encode_signed r).1 hd
  have had : Proof K ad (E a) := reverseDeductionCode_ok hz (encode_signed x).1 (encode_signed a).1 he
  have hfk : Proof K f (Bootstrapping.neg ℒₒᵣ (E r) ^⋎ E (imp a y)) :=
    ⟨hf.1,derivation_extend (fun _ h => (not_listed_empty _ h).elim) hf.2⟩
  have hay : Proof K ay (encodeFormula (imp a y)) :=
    mpProofProgram_checked (encode_signed r).1 (encode_signed (imp a y)).1 hfk hrd
  rw [encode_imp,(encode_signed a).2.2] at hay
  have hyd : Proof K yd (E y) :=
    mpProofProgram_checked (encode_signed a).1 (encode_signed y).1 hay had
  have hfix : shift ℒₒᵣ (Bootstrapping.neg ℒₒᵣ (E x)) = Bootstrapping.neg ℒₒᵣ (E x) := by
    dsimp only [E]
    rw [shift_neg (L:=ℒₒᵣ) (encode_signed x).1,encodeFormula_closed_shift hx]
  have h := exactDeductionCode_ok hz (encode_signed x).1 hfix (encode_signed y).1 hyd
  have ev : distP.eval ⟪x,r,a,y,d,e,f⟫ = exactDeductionCode (E x) (E y) yd := by
    simp only [yd,ay,rd,ad,E,reverseDeductionCode,exactDeductionCode,distP,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
      Program.eval_arg,pi₁_pair,pi₂_pair,encodeFormulaP_exact,interp_imp]
  rw [ev]
  exact h

end
end PropSnd.NumeralRule.NativeD1Wire
