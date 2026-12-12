import PropSnd.NumeralRule.NativeUniversalIntroPR
import PropSnd.NumeralRule.NativeStepTerminalCompose

namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic Program NativeOpen NativeShiftProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

open private impUse from PropSnd.NumeralRule.NativeStepTerminalCompose
open private SeqProof seqAll seqOr from PropSnd.NumeralRule.NativeQuantifierTranspose

/-- Native universal introduction under one arbitrary free-parameter
hypothesis. Input ⟪H,M,d⟫: d proves shift(H) → free(M). The shift is
essential even though H has no unbound de Bruijn indices. -/
def nativeAllWithHypP : Program :=
  let H := .fst .arg
  let M := .fst (.snd .arg)
  let d := .snd (.snd .arg)
  let nH := .call nativeNegProgram H
  let U := .call nativeAllTargetP M
  let O := .plus (.pair (.constant 5) (.pair nH U)) .one
  let S := .ins O .zero
  let R := .ins nH (.ins U S)
  let A := .call shiftFormulaP H
  let B := .call freeP M
  let E := .ins B (.call shiftSetP R)
  let J := impUse E A B d
  let I := .plus (.pair R (.pair (.constant 4) (.pair M J))) .one
  .plus (.pair S (.pair (.constant 3) (.pair nH (.pair U I)))) .one

theorem nativeAllWithHypP_primrec : Primrec (Native.run nativeAllWithHypP) :=
  Native.run_primrec _

theorem nativeAllWithHypP_ok {K H M d : V}
    (hH : IsFormula ℒₒᵣ H) (hM : IsSemiformula ℒₒᵣ 1 M)
    (hd : Proof K d (neg ℒₒᵣ (shift ℒₒᵣ H) ^⋎ free ℒₒᵣ M)) :
    Proof K (nativeAllWithHypP.eval ⟪H,M,d⟫) (neg ℒₒᵣ H ^⋎ (^∀ M)) := by
  let nH := neg ℒₒᵣ H
  let U := ^∀ M
  let O := nH ^⋎ U
  let S : V := {O}
  let R := insert nH (insert U S)
  let A := shift ℒₒᵣ H
  let B := free ℒₒᵣ M
  let E := insert B (setShift ℒₒᵣ R)
  let J := (impUse (.fst .arg) (.fst (.snd .arg)) (.fst (.snd (.snd .arg)))
          (.snd (.snd (.snd .arg)))).eval ⟪E,A,B,d⟫
  have hU : IsFormula ℒₒᵣ U := by simp [U,hM]
  have hO : IsFormula ℒₒᵣ O := by simp [O,nH,hH,hU]
  have hS : IsFormulaSet ℒₒᵣ S := by simp [S,hO]
  have hR : IsFormulaSet ℒₒᵣ R := by simp [R,hS,hU,nH,hH]
  have hB : IsFormula ℒₒᵣ B := hM.free
  have hA : IsFormula ℒₒᵣ A := hH.shift
  have hE : IsFormulaSet ℒₒᵣ E := by simp [E,hB,hR]
  have hmem : neg ℒₒᵣ A ∈ E := by
    have h0 : nH ∈ R := by simp [R]
    have hx := (mem_setShift_iff (L:=ℒₒᵣ)).mpr ⟨nH,h0,rfl⟩
    change shift ℒₒᵣ (neg ℒₒᵣ H) ∈ setShift ℒₒᵣ R at hx
    rw [shift_neg hH] at hx
    simp [E,A,hx]
  have HJ : SeqProof K J E := impUse_ok hE hA hB hmem (by simp [E]) hd
  have HI : SeqProof K (allIntro R M J) R :=
    seqAll hR (show (^∀ M) ∈ R by simp [R,U]) HJ
  have HO := seqOr hS (show O ∈ S by simp [S]) HI
  have en : nativeNegProgram.eval H = nH := nativeNegCode_exact hH.isUFormula
  have eH : shiftFormulaP.eval H = A := shiftFormulaOut_exact H hH.isUFormula
  have eR := shiftSetP_exact R hR
  simp only [R,S,O,U,singleton_eq_insert,emptyset_def,qqAll,qqOr] at eR
  have e : nativeAllWithHypP.eval ⟪H,M,d⟫ = orIntro S nH U (allIntro R M J) := by
    simp [nativeAllWithHypP,impUse,nativeAllTargetP,freeP_exact hM,en,eH,eR,
      nH,U,O,S,R,A,B,E,J,qqAll,qqOr,orIntro,allIntro,singleton_eq_insert,emptyset_def]
  simpa only [e] using HO

private def allHypInP : Program :=
  let A := .call shiftFormulaP (.fst .arg)
  .plus (.pair (.constant 5) (.pair (.call nativeNegProgram A) (.call freeP (.snd .arg)))) .one

private def allHypOutP : Program :=
  .plus (.pair (.constant 5) (.pair (.call nativeNegProgram (.fst .arg)) (.call nativeAllTargetP (.snd .arg)))) .one

private theorem allHypInP_exact (H M : V) (hH : IsFormula ℒₒᵣ H) (hM : IsSemiformula ℒₒᵣ 1 M) :
    allHypInP.eval ⟪H,M⟫ = neg ℒₒᵣ (shift ℒₒᵣ H) ^⋎ free ℒₒᵣ M := by
  have ea : shiftFormulaP.eval H = shift ℒₒᵣ H := shiftFormulaOut_exact H hH.isUFormula
  have en : nativeNegProgram.eval (shift ℒₒᵣ H) = neg ℒₒᵣ (shift ℒₒᵣ H) :=
    nativeNegCode_exact hH.shift.isUFormula
  simp [allHypInP,ea,en,freeP_exact hM,qqOr]

private theorem allHypOutP_exact (H M : V) (hH : IsFormula ℒₒᵣ H) :
    allHypOutP.eval ⟪H,M⟫ = neg ℒₒᵣ H ^⋎ (^∀ M) := by
  have en : nativeNegProgram.eval H = neg ℒₒᵣ H := nativeNegCode_exact hH.isUFormula
  simp [allHypOutP,en,nativeAllTargetP_exact,qqOr]

def nativeAllHypVerification : Sentence ℒₒᵣ :=
  “∀ H M d, !(isSemiformula ℒₒᵣ).sigma 0 H ∧ !(isSemiformula ℒₒᵣ).sigma 1 M →
    ∀ v a, !pairDef v H M ∧ !allHypInP.graph a v ∧ !((𝗣𝗔 : ArithmeticTheory).proof).sigma d a →
      ∃ t u e y, !pairDef u M d ∧ !pairDef t H u ∧ !nativeAllWithHypP.graph e t ∧
        !allHypOutP.graph y v ∧ !((𝗣𝗔 : ArithmeticTheory).proof).sigma e y”

theorem paVerifiesNativeAllWithHyp : (𝗣𝗔 : ArithmeticTheory) ⊢ nativeAllHypVerification := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro Z _ _
  change Semiformula.Evalbm Z ![] nativeAllHypVerification
  simp [nativeAllHypVerification,(Program.impl _).spec.iff]
  intro H M d hH hM hd
  change (𝗣𝗔 : ArithmeticTheory).Proof d (allHypInP.eval ⟪H,M⟫) at hd
  change (𝗣𝗔 : ArithmeticTheory).Proof (nativeAllWithHypP.eval ⟪H,M,d⟫)
    (allHypOutP.eval ⟪H,M⟫)
  rw [allHypInP_exact H M hH hM] at hd
  rw [allHypOutP_exact H M hH]
  exact (proof_empty _ _).mp (nativeAllWithHypP_ok hH hM ((proof_empty _ _).mpr hd))

end
end PropSnd.NumeralRule.FinitePAProof
