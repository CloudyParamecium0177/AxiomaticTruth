import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.Interpretation
import PropSnd.NumeralRule.NativeCheckedRejection
import PropSnd.NumeralRule.WitnessVectorBase
import PropSnd.NumeralRule.NativeFixedNormalizeInstance

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open PropSnd.Definability NativeAbstraction NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1900000

private def illegalP : Program :=
  .condEq (.call .sentenceTest .arg) .one .zero .one

private theorem illegal_exact (w : V) : illegalP.eval w = 1 ↔ ¬Sent w := by
  by_cases h : Sent w
  · simp [illegalP,h,(Program.sentencePass w).mpr h]
  · have e : Program.sentenceTest.eval w ≠ 1 := fun e => h ((Program.sentencePass w).mp e)
    simp [illegalP,h,e]

private def terminalLiteralP : Program := .imp (.allQ .zero (.fst .arg)) (.snd .arg)

theorem terminalLiteralP_eval (m w : V) :
    terminalLiteralP.eval ⟪m,w⟫ = imp (allQ 0 m) w := by
  simp [terminalLiteralP,interp_imp,interp_allQ]

/-- Reject a specific candidate native proof of the literal terminal
implication. The two syntactic rejection cases are decided by the actual
sentence test; otherwise use the verified Σ₁ rejection of a named PA
proof on the converted vector extension. -/
noncomputable def vectorTerminalReject : 𝚺₁.Semisentence 2 := .mkSigma
  “d s. ∃ K t w m j a u z, !pairDef s K t ∧ !pairDef t w m ∧ !pairDef z m w ∧
    !vectorToSeqP.graph j K ∧ !(Program.allQ .zero .arg).graph a m ∧
    !terminalLiteralP.graph u z ∧
    (!illegalP.graph 1 w ∨ !illegalP.graph 1 a ∨ !NativeCheckedRejection.rejectProof d j u)”

theorem vectorTerminalReject_read (p : V) (K w m : V) :
    Semiformula.Evalbm V ![p,⟪K,⟪w,m⟫⟫] vectorTerminalReject.val ↔
      ¬Sent w ∨ ¬Sent (allQ 0 m) ∨
        ¬FinitePAProof.Proof (encodePremises (vectorToSeq K)) p
          (encodeFormula (imp (allQ 0 m) w)) := by
  simp [vectorTerminalReject,(vectorToSeqP.impl (V:=V)).spec.iff,vectorToSeq,
    (Program.impl (V:=V) (Program.allQ .zero .arg)).spec.iff,interp_allQ,
    (Program.impl (V:=V) terminalLiteralP).spec.iff,terminalLiteralP_eval,
    (Program.impl (V:=V) illegalP).spec.iff,NativeCheckedRejection.rejectProof_exact]
  change (1 = illegalP.eval w ∨ 1 = illegalP.eval (allQ 0 m) ∨ _) ↔ _
  have E (x : V) : (1 = illegalP.eval x) ↔ ¬Sent x := eq_comm.trans (illegal_exact x)
  rw [E w,E (allQ 0 m)]

open private eval_terminal from PropSnd.NumeralRule.Interpretation in
theorem vectorTerminalReject_all (K w m : V) :
    (∀ p, Semiformula.Evalbm V ![p,⟪K,⟪w,m⟫⟫] vectorTerminalReject.val) ↔
      ¬Semiformula.Evalbm V ![K,w,m] (Internal.terminal vectorNamedProvability) := by
  rw [eval_terminal]
  simp only [vectorTerminalReject_read,vectorNamedProvability_exact,Matrix.cons_val_zero,Matrix.cons_val_one,
    FinitePAProof.Provable]
  classical
  by_cases hw : Sent w <;> by_cases hm : Sent (allQ 0 m) <;> simp [hw,hm,not_exists]

end PropSnd.NumeralRule.PositiveHistory
