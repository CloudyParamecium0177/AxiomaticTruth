import PropSnd.NumeralRule.NativeContextMPPR
import PropSnd.NumeralRule.NativeStepTerminalCompose

namespace PropSnd.NumeralRule.NativeFreshTransport
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeContextMPPR
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private abbrev PA := (𝗣𝗔 : ArithmeticTheory)

open private impUse from PropSnd.NumeralRule.NativeStepTerminalCompose
open private SequentProof from PropSnd.NumeralRule.FinitePremiseReverse

private def negP (p : Program) := Program.call nativeNegProgram p
private def impP (p q : Program) := Program.plus (.pair (.constant 5) (.pair (negP p) q)) .one

/-- Input ⟪g,p,q,d⟫ with a premise-free actual PA proof of g→p→q.
Return the actual checked three-member sequent ¬g,¬p,q. -/
def unsealImpTwoP : Program :=
  let g := Program.fst .arg
  let p := Program.fst (.snd .arg)
  let q := Program.fst (.snd (.snd .arg))
  let d := Program.snd (.snd (.snd .arg))
  let I := impP p q
  let S := Program.ins (negP g) (.ins (negP p) (.ins q .zero))
  let use := impUse (.fst .arg) (.fst (.snd .arg)) (.fst (.snd (.snd .arg))) (.snd (.snd (.snd .arg)))
  let D := Program.call use (.pair (.ins I S) (.pair g (.pair I d)))
  let W := Program.plus (.pair (.ins p S) (.pair .zero p)) .one
  .call contextMPP (.pair p (.pair q (.pair S (.pair D W))))

theorem unsealImpTwoP_primrec : Primrec (Native.run unsealImpTwoP) := Native.run_primrec _

set_option maxHeartbeats 950000 in
theorem unsealImpTwoP_checked {g p q d : V}
    (hg : IsFormula ℒₒᵣ g) (hp : IsFormula ℒₒᵣ p) (hq : IsFormula ℒₒᵣ q)
    (hd : Proof 0 d (qqOr (neg ℒₒᵣ g) (qqOr (neg ℒₒᵣ p) q))) :
    PA.DerivationOf (unsealImpTwoP.eval ⟪g,p,q,d⟫)
      (insert (neg ℒₒᵣ g) (insert (neg ℒₒᵣ p) ({q}:V))) := by
  let I := qqOr (neg ℒₒᵣ p) q
  let S : V := insert (neg ℒₒᵣ g) (insert (neg ℒₒᵣ p) ({q}:V))
  let U := insert I S
  let W := axL (insert p S) p
  let D := (impUse (.fst .arg) (.fst (.snd .arg)) (.fst (.snd (.snd .arg)))
          (.snd (.snd (.snd .arg)))).eval ⟪U,g,I,d⟫
  have hS : IsFormulaSet ℒₒᵣ S := by simp [S,hg,hp,hq]
  have hI : IsFormula ℒₒᵣ I := by simp [I,hp,hq]
  have hU : IsFormulaSet ℒₒᵣ U := by simp [U,hI,hS]
  have he : SequentProof 0 D U := impUse_ok hU hg hI (by simp [U,S]) (by simp [U]) hd
  have he' : PA.Derivation D := (derivation_empty D).mp he.2
  have hw : PA.DerivationOf W (insert p S) :=
    ⟨by simp [W],Theory.Derivation.axL (by simp [hp,hS]) (by simp) (by simp [S])⟩
  have ec : unsealImpTwoP.eval ⟪g,p,q,d⟫ = contextMPP.eval ⟪p,q,S,D,W⟫ := by
    have enG : nativeNegProgram.eval g = neg ℒₒᵣ g := nativeNegCode_exact hg.isUFormula
    have enP : nativeNegProgram.eval p = neg ℒₒᵣ p := nativeNegCode_exact hp.isUFormula
    simp [unsealImpTwoP,negP,impP,qqOr,enG,enP,S,U,I,W,D,axL,←emptyset_def]
  rw [ec]
  have hD : fstIdx D ⊆ insert (neg ℒₒᵣ p ^⋎ q) S := by
    rw [he.1]
  have hW : fstIdx W ⊆ insert p S := by
    rw [hw.1]
  exact contextMPP_checked hp hq hS (by simp [S]) he' hD hw.2 hW

end
end PropSnd.NumeralRule.NativeFreshTransport
