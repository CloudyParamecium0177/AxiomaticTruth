import PropSnd.NumeralRule.NativeStepTerminalCompose
import PropSnd.NumeralRule.NativeStepProgram
import PropSnd.NumeralRule.NativeRankMonoPR

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NamedEncode NativeRankMono NativeStepProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)

open PropSnd.Arithmetic.Code

open private encodedAtP encodedAtP_eval from PropSnd.NumeralRule.NativeRankMonoPR

private theorem eneg (p : V) : encodeFormula (Code.neg p) = neg ℒₒᵣ (encodeFormula p) := by
  rw [←(encode_signed p).2.2]
  simp [encodeFormula,formulaPair_neg]

/-- The actual monotonicity derivation already proves the required
contrapositive sequent. Close it in its original order. -/
def negativeBackP (b : Semisentence ℒₒᵣ 2) : Program :=
  let t := Program.pair .one .arg
  let lo := encodedAtP b
  let hi := Program.call (encodedAtP b) (.pair (.plus (.fst .arg) .one) (.snd .arg))
  NativeLow.finishP hi (.call nativeNegProgram lo) (.call (monoCoreP b) t)

attribute [local irreducible] monoCoreP nativeNegProgram in
theorem negativeBackP_checked (b : Semisentence ℒₒᵣ 2) (i K w : V) :
    Proof 0 ((negativeBackP b).eval ⟪i,K,w⟫) (encodeFormula (Code.imp
      (Code.neg (Internal.atCode b (i+1) K w)) (Code.neg (Internal.atCode b i K w)))) := by
  let lo := encodeFormula (Internal.atCode b i K w)
  let hi := encodeFormula (Internal.atCode b (i+1) K w)
  have h₁ : IsFormula ℒₒᵣ lo := (encode_signed _).1
  have h₂ : IsFormula ℒₒᵣ hi := (encode_signed _).1
  have he : nativeNegProgram.eval lo = neg ℒₒᵣ lo := nativeNegCode_exact h₁.isUFormula
  have h := NativeLow.finish_code h₂ h₁.neg (monoCoreP_checked b 1 i K w)
  have e : (negativeBackP b).eval ⟪i,K,w⟫ =
      NativeLow.finish hi (neg ℒₒᵣ lo) ((monoCoreP b).eval ⟪1,i,K,w⟫) := by
    simp only [negativeBackP,NativeLow.eval_finishP,Program.eval_call,Program.eval_pair,
      Program.eval_fst,Program.eval_snd,Program.eval_arg,Program.eval_plus,Program.eval_one,
      pi₁_pair,pi₂_pair,encodedAtP_eval,he,lo,hi]
  rw [e,encode_imp,(encode_signed _).2.2,eneg,eneg,proof_empty]
  rw [h₂.isUFormula.neg_neg]
  exact h

/-- Input ⟪⟪i,K,w⟫,d⟫. d proves exactly the preceding STEP instance.
This computes the inherited negative component at rank i+2. -/
def firstNegativeP (b : Semisentence ℒₒᵣ 2) : Program :=
  let x := Program.fst .arg
  let d := Program.snd .arg
  let i := Program.fst x
  let K := Program.fst (.snd x)
  let high := Program.pair (.plus i .one) (.snd x)
  let applyAt := fun a => Program.call (Internal.atProgram b) a
  let T := Program.neg (applyAt high)
  let A := Program.neg (applyAt x)
  let r := Program.pair (.plus i .one) (.pair K A)
  let u := applyAt r
  let v := applyAt (.pair (.plus (.plus i .one) .one) (.pair K A))
  let c := fun a b' c' y z => Program.call namedTerminalComposeP
    (.pair a (.pair b' (.pair c' (.pair y z))))
  let g := c T A u (.call (negativeBackP b) x) d
  c T u v g (.call (rankMonoP b) (.pair .one r))

theorem firstNegativeP_primrec (b : Semisentence ℒₒᵣ 2) : Primrec (Native.run (firstNegativeP b)) :=
  Native.run_primrec _

attribute [local irreducible] namedTerminalComposeP negativeBackP rankMonoP Internal.atProgram in
theorem firstNegativeP_checked (b : Semisentence ℒₒᵣ 2) (i K w d : V)
    (hd : Proof 0 d ((stepTargetProgram b).eval ⟪i,K,w⟫)) :
    let T := Code.neg (Internal.atCode b (i+1) K w)
    let A := Code.neg (Internal.atCode b i K w)
    Proof 0 ((firstNegativeP b).eval ⟪⟪i,K,w⟫,d⟫)
      (encodeFormula (Code.imp T (Internal.atCode b (i+1+1) K A))) := by
  intro T A
  rw [stepTargetProgram_exact] at hd
  have h := namedTerminalComposeP_ok (negativeBackP_checked b i K w) hd
  have h' := namedTerminalComposeP_ok h (rankMonoP_checked b 1 (i+1) K A)
  simpa only [T,A,firstNegativeP,Internal.eval_atProgram,Program.eval_call,Program.eval_pair,
    Program.eval_fst,Program.eval_snd,Program.eval_arg,Program.eval_plus,Program.eval_one,
    pi₁_pair,pi₂_pair,interp_neg] using h'

end
end PropSnd.NumeralRule.NativeJointTerminal

