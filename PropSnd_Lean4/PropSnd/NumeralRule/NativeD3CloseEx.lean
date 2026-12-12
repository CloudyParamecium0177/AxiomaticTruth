import PropSnd.NumeralRule.NativeUniversalHypIntroPR
import PropSnd.NumeralRule.NativeDeductiveCheck

/-! Closing an existential guard on the left, followed by two universal
introductions. Free names in the payload shift at each opening. -/
namespace PropSnd.NumeralRule.NativeD3PR
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram NativeDeductive
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open private impUse from PropSnd.NumeralRule.NativeStepTerminalCompose
open private SeqProof seqAll seqOr from PropSnd.NumeralRule.NativeQuantifierTranspose

def closeEx : Program :=
  let M := Program.fst .arg
  let H := Program.fst (.snd .arg)
  let d := Program.snd (.snd .arg)
  let N := Program.call nativeNegProgram M
  let U := Program.call nativeAllTargetP N
  let O := Program.plus (.pair (.constant 5) (.pair U H)) .one
  let S := Program.ins O .zero
  let R := Program.ins U (.ins H S)
  let A := Program.call freeP M
  let B := Program.call shiftFormulaP H
  let E := Program.ins (.call freeP N) (.call shiftSetP R)
  let J := impUse E A B d
  let I := Program.plus (.pair R (.pair (.constant 4) (.pair N J))) .one
  .plus (.pair S (.pair (.constant 3) (.pair U (.pair H I)))) .one

theorem closeEx_ok {M H d : V} (hm : IsSemiformula ℒₒᵣ 1 M) (hh : IsFormula ℒₒᵣ H)
    (hd : Proof 0 d (neg ℒₒᵣ (free ℒₒᵣ M) ^⋎ shift ℒₒᵣ H)) :
    Proof 0 (closeEx.eval ⟪M,H,d⟫) (neg ℒₒᵣ (^∃ M) ^⋎ H) := by
  let N := neg ℒₒᵣ M
  let U := ^∀ N
  let O := U ^⋎ H
  let S : V := {O}
  let R := insert U (insert H S)
  let A := free ℒₒᵣ M
  let B := shift ℒₒᵣ H
  let E := insert (free ℒₒᵣ N) (setShift ℒₒᵣ R)
  let J := (impUse (.fst .arg) (.fst (.snd .arg)) (.fst (.snd (.snd .arg)))
          (.snd (.snd (.snd .arg)))).eval ⟪E,A,B,d⟫
  have hn : IsSemiformula ℒₒᵣ 1 N := hm.neg
  have hU : IsFormula ℒₒᵣ U := by simp [U,hn]
  have hO : IsFormula ℒₒᵣ O := by simp [O,hh,hU]
  have hS : IsFormulaSet ℒₒᵣ S := by simp [S,hO]
  have hR : IsFormulaSet ℒₒᵣ R := by simp [R,hS,hU,hh]
  have hE : IsFormulaSet ℒₒᵣ E := by simp [E,hn.free,hR]
  have hmem : neg ℒₒᵣ A ∈ E := by
    have he : free ℒₒᵣ N = neg ℒₒᵣ A := by
      unfold N A free substs1
      rw [shift_neg hm,substs_neg hm.shift (by simp : IsSemitermVec ℒₒᵣ (1:V) 0 (?[ (^&0 : V)]))]
    simp [E,he]
  have hB : B ∈ E := by
    apply mem_bitInsert_iff.mpr
    exact Or.inr ((mem_setShift_iff (L:=ℒₒᵣ)).mpr ⟨H,by simp [R],rfl⟩)
  have HJ : SeqProof 0 J E := impUse_ok hE hm.free hh.shift hmem hB hd
  have HI : SeqProof 0 (allIntro R N J) R :=
    seqAll hR (show (^∀ N) ∈ R by simp [R,U]) HJ
  have HO := seqOr hS (show O ∈ S by simp [S]) HI
  have en : nativeNegProgram.eval M = N := nativeNegCode_exact hm.isUFormula
  have eH : shiftFormulaP.eval H = B := shiftFormulaOut_exact H hh.isUFormula
  have eR := shiftSetP_exact R hR
  simp only [R,S,O,U,singleton_eq_insert,emptyset_def,qqAll,qqOr] at eR
  have e : closeEx.eval ⟪M,H,d⟫ = orIntro S U H (allIntro R N J) := by
    simp [closeEx,impUse,nativeAllTargetP,freeP_exact hm,freeP_exact hn,en,eH,eR,
      U,O,S,R,A,B,E,J,qqAll,qqOr,orIntro,allIntro,singleton_eq_insert,emptyset_def]
  rw [neg_ex hm.isUFormula,e]
  exact HO

private def payload (x : Program) := Program.snd (.minus x .one)

def closeGuard : Program :=
  let v := payload (.fst .arg)
  let m := Program.call nativeNegProgram (payload (.fst v))
  .call closeEx (.pair m (.pair (.snd v) (.snd .arg)))

attribute [local irreducible] closeEx nativeNegProgram in
theorem closeGuard_ok (M : F V 1) (H : Form V) {d : V}
    (hd : Proof 0 d (M.free ➝ H.shift).val) :
    Proof 0 (closeGuard.eval ⟪((∃' M) ➝ H).val,d⟫) ((∃' M) ➝ H).val := by
  have hm : IsSemiformula ℒₒᵣ 1 M.val := by exact_mod_cast M.isSemiformula
  have en : nativeNegProgram.eval (neg ℒₒᵣ M.val) = neg ℒₒᵣ (neg ℒₒᵣ M.val) := nativeNegCode_exact hm.neg.isUFormula
  have e : closeGuard.eval ⟪((∃' M) ➝ H).val,d⟫ = closeEx.eval ⟪M.val,H.val,d⟫ := by
    simp only [closeGuard,payload,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
      Program.eval_arg,Program.eval_minus,Program.eval_one,pi₁_pair,pi₂_pair,
      Bootstrapping.Semiformula.val_imp,Bootstrapping.imp,Bootstrapping.Semiformula.val_ex,
      neg_ex hm.isUFormula,qqOr,qqAll,add_tsub_cancel_right,en,hm.isUFormula.neg_neg]
  rw [e]
  exact closeEx_ok hm H.isSemiformula hd

def closeTwo : Program :=
  let m := payload (.fst .arg)
  let w := Program.call freeP m
  let b := payload w
  let x := Program.call freeP b
  let e := Program.call closeGuard (.pair x (.snd .arg))
  .call nativeAllIntroP (.pair m (.call nativeAllIntroP (.pair b e)))

attribute [local irreducible] closeGuard nativeAllIntroP freeP in
theorem closeTwo_ok (m : F V 1) (b : F V 1) (M : F V 1) (H : Form V) {d : V}
    (hm : m.free = ∀' b) (hb : b.free = (∃' M) ➝ H)
    (hd : Proof 0 d (M.free ➝ H.shift).val) :
    Proof 0 (closeTwo.eval ⟪(∀' m : Form V).val,d⟫) (∀' m : Form V).val := by
  have vm : IsSemiformula ℒₒᵣ 1 m.val := by exact_mod_cast m.isSemiformula
  have vb : IsSemiformula ℒₒᵣ 1 b.val := by exact_mod_cast b.isSemiformula
  have e₁ : freeP.eval m.val = (∀' b : Form V).val :=
    (freeP_exact vm).trans (congrArg (fun t : Form V => t.val) hm)
  have e₂ : freeP.eval b.val = ((∃' M) ➝ H).val :=
    (freeP_exact vb).trans (congrArg (fun t : Form V => t.val) hb)
  have eh := closeGuard_ok M H hd
  have e₃ : free ℒₒᵣ b.val = ((∃' M) ➝ H).val := congrArg (fun t : Form V => t.val) hb
  rw [←e₃] at eh
  have hh := nativeAllIntroP_ok vb eh
  rw [e₃] at hh
  have e₄ : free ℒₒᵣ m.val = ^∀ b.val := congrArg (fun t : Form V => t.val) hm
  rw [←e₄] at hh
  simp only [closeTwo,payload,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,Program.eval_minus,Program.eval_one,pi₁_pair,pi₂_pair,
    Bootstrapping.Semiformula.val_all,qqAll,add_tsub_cancel_right,e₁,e₂]
  exact nativeAllIntroP_ok vm hh

end
end PropSnd.NumeralRule.NativeD3PR
