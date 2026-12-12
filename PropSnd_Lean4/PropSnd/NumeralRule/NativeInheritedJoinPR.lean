import PropSnd.NumeralRule.NativeExistentialIntroPR
import PropSnd.NumeralRule.NativeStepTerminalCompose
import PropSnd.NumeralRule.NativeSealTransportPR

namespace PropSnd.NumeralRule.NativeInheritedArithmetic
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeOpen
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
set_option maxHeartbeats 900000
open private impUse from PropSnd.NumeralRule.NativeStepTerminalCompose

private def psnd : Nat → Program
  | 0 => .arg
  | n+1 => .snd (psnd n)
private def pfst (n : Nat) : Program := .fst (psnd n)
private def execNode (n : Nat) (s h : Program) : Program :=
  .plus (.pair s (.pair (.constant n) h)) .one

/-- Combine the inherited branch's guarded arithmetic terminal and
universal range query, then introduce their selected existential witness. -/
def inheritedJoinP : Program :=
  let ga := pfst 0
  let gb := pfst 1
  let m := pfst 2
  let t := pfst 3
  let a := pfst 4
  let b := pfst 5
  let dl := pfst 6
  let dr := psnd 7
  let e := .plus (.pair (.constant 7) m) .one
  let S := .ins (.call nativeNegProgram gb) (.ins (.call nativeNegProgram ga) (.ins e .zero))
  let U := .ins (.plus (.pair (.constant 4) (.pair a b)) .one) S
  let l := impUse (.ins a U) ga a dl
  let r := impUse (.ins b U) gb b dr
  let c := execNode 2 U (.pair a (.pair b (.pair l r)))
  let d := execNode 5 S (.pair m (.pair t c))
  .call sealTransportP (.pair gb (.pair ga (.pair e d)))

theorem inheritedJoinP_primrec : Primrec (Native.run inheritedJoinP) := Native.run_primrec _

attribute [local irreducible] sealTransportP nativeNegProgram in
theorem inheritedJoinP_checked {ga gb m t a b dl dr : V}
    (hga : IsFormula ℒₒᵣ ga) (hgb : IsFormula ℒₒᵣ gb)
    (hm : IsSemiformula ℒₒᵣ 1 m) (ht : IsTerm ℒₒᵣ t)
    (ha : IsFormula ℒₒᵣ a) (hb : IsFormula ℒₒᵣ b)
    (heq : substs1 ℒₒᵣ t m = a ^⋏ b)
    (hdl : Proof 0 dl (neg ℒₒᵣ ga ^⋎ a))
    (hdr : Proof 0 dr (neg ℒₒᵣ gb ^⋎ b)) :
    Proof 0 (inheritedJoinP.eval ⟪ga,gb,m,t,a,b,dl,dr⟫)
      (neg ℒₒᵣ ga ^⋎ (neg ℒₒᵣ gb ^⋎ (^∃ m))) := by
  let e : V := ^∃ m
  let S : V := insert (neg ℒₒᵣ gb) (insert (neg ℒₒᵣ ga) ({e}:V))
  let U := insert (a ^⋏ b) S
  let L := insert a U
  let R := insert b U
  let pp := impUse (.fst .arg) (.fst (.snd .arg)) (.fst (.snd (.snd .arg))) (.snd (.snd (.snd .arg)))
  let l := pp.eval ⟪L,ga,a,dl⟫
  let r := pp.eval ⟪R,gb,b,dr⟫
  let c := andIntro U a b l r
  let d := exIntro S m t c
  have hE : IsFormula ℒₒᵣ e := by simp [e,hm]
  have hS : IsFormulaSet ℒₒᵣ S := by simp [S,hE,hga,hgb]
  have hU : IsFormulaSet ℒₒᵣ U := by simp [U,hS,ha,hb]
  have hl := impUse_ok (s:=L) (by simp [L,ha,hU]) hga ha
    (by simp [L,U,S]) (by simp [L]) hdl
  have hr := impUse_ok (s:=R) (by simp [R,hb,hU]) hgb hb
    (by simp [R,U,S]) (by simp [R]) hdr
  have hc : (𝗣𝗔 : ArithmeticTheory).DerivationOf c U := ⟨by simp [c],
    Theory.Derivation.andIntro (by simp [U]) ⟨hl.1,(derivation_empty _).mp hl.2⟩
      ⟨hr.1,(derivation_empty _).mp hr.2⟩⟩
  have hx : (𝗣𝗔 : ArithmeticTheory).DerivationOf c (insert (substs1 ℒₒᵣ t m) S) := by
    rw [heq]; exact hc
  have hd : (𝗣𝗔 : ArithmeticTheory).DerivationOf d S := ⟨by simp [d],
    Theory.Derivation.exIntro (by simp [S,e]) ht hx⟩
  have hfin := sealTransportP_checked hgb hga hE hd.1 ((derivation_empty _).mpr hd.2)
  have ena : nativeNegProgram.eval ga = neg ℒₒᵣ ga := nativeNegCode_exact hga.isUFormula
  have enb : nativeNegProgram.eval gb = neg ℒₒᵣ gb := nativeNegCode_exact hgb.isUFormula
  have ed : inheritedJoinP.eval ⟪ga,gb,m,t,a,b,dl,dr⟫ = sealTransportP.eval ⟪gb,ga,e,d⟫ := by
    simp [inheritedJoinP,psnd,pfst,execNode,ena,enb,e,S,U,L,R,l,r,pp,c,d,
      qqEx,qqAnd,exIntro,andIntro,impUse,←emptyset_def]
  rw [ed]
  exact hfin

end
end PropSnd.NumeralRule.NativeInheritedArithmetic
