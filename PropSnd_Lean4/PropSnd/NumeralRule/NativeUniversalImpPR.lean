import PropSnd.NumeralRule.NativeUniversalElimPR
import PropSnd.NumeralRule.NativeOpenFormulaProgram

/-! A uniform native tautology certificate which takes an arbitrary internal
one-place matrix, not a fixed external quotation. It uses literal
substitution and no prior proof of the universal premise. -/
namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic NativeOpen
open scoped LO.FirstOrder.Arithmetic
noncomputable section

attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def pp3 (a b c : Program) := Program.pair a (.pair b c)

private def pp5 (s : Program) (i : Nat) (p q d : Program) :=
  Program.plus (.pair s (.pair (.constant i) (pp3 p q d))) .one

private def nativeBin (i : Nat) (p q : Program) := Program.plus (pp3 (.constant i) p q) .one

private def nativeQuant (i : Nat) (m : Program) := Program.plus (.pair (.constant i) m) .one

/-- Input ⟪m,t⟫. Concludes the actual NNF implication (∀m) → m[t]. -/
def universalImpProgram : Program :=
  let m := Program.fst .arg
  let t := Program.snd .arg
  let b := Program.call substs1P (.pair t m)
  let n := Program.call nativeNegProgram m
  let nb := Program.call nativeNegProgram b
  let N := nativeQuant 7 n
  let C := nativeBin 5 N b
  let S := Program.ins C .zero
  let R := Program.ins N (.ins b S)
  let d := Program.plus (pp3 (.ins nb R) .zero b) .one
  pp5 S 3 N b (pp5 R 5 n t d)

theorem universalImpProgram_primrec : Primrec (Native.run universalImpProgram) :=
  Native.run_primrec _

set_option maxHeartbeats 1100000 in
theorem universalImpProgram_checked {m t : V} (hm : IsSemiformula ℒₒᵣ 1 m)
    (ht : IsTerm ℒₒᵣ t) :
    Proof 0 (universalImpProgram.eval ⟪m,t⟫)
      (qqOr (neg ℒₒᵣ (qqAll m)) (substs1 ℒₒᵣ t m)) := by
  let b := substs1 ℒₒᵣ t m
  let n := neg ℒₒᵣ m
  let nb := neg ℒₒᵣ b
  let N := qqEx n
  let C := qqOr N b
  let S : V := insert C ∅
  let R : V := insert N (insert b S)
  let da := axL (insert nb R) b
  let db := exIntro R n t da
  have hf : IsFormula ℒₒᵣ b := IsSemiformula.substs1 ht hm
  have hn : IsSemiformula ℒₒᵣ 1 n := hm.neg
  have hN : IsFormula ℒₒᵣ N := by simp [N,hn]
  have hC : IsFormula ℒₒᵣ C := by simp [C,hN,hf]
  have hR : IsFormulaSet ℒₒᵣ R := by simp [R,S,hN,hf,hC]
  have hd : (𝗣𝗔 : ArithmeticTheory).DerivationOf da (insert nb R) :=
    ⟨by simp [da],Theory.Derivation.axL (by simp [nb,hf,hR]) (by simp [R]) (by simp [nb])⟩
  have ei : substs1 ℒₒᵣ t n = nb := by
    exact substs_neg hm (by simp [ht] : IsSemitermVec ℒₒᵣ (1:V) 0 (?[t]))
  have he : (𝗣𝗔 : ArithmeticTheory).DerivationOf db R :=
    ⟨by simp [db],Theory.Derivation.exIntro (by simp [R,N]) ht (ei.symm ▸ hd)⟩
  have ec : universalImpProgram.eval ⟪m,t⟫ = orIntro S N b db := by
    have en : nativeNegProgram.eval m = n := nativeNegCode_exact hm.isUFormula
    have eb : nativeNegProgram.eval b = nb := nativeNegCode_exact hf.isUFormula
    have es : substs1P.eval ⟪t,m⟫ = b := substs1P_exact ht hm
    simp [universalImpProgram,pp3,pp5,nativeQuant,nativeBin,es,en,eb,C,N,S,R,
      da,db,orIntro,exIntro,axL,qqOr,qqEx,←emptyset_def]
  have H : (𝗣𝗔 : ArithmeticTheory).Proof (orIntro S N b db) C :=
    ⟨by simp [S],Theory.Derivation.orIntro (by simp [S,C]) he⟩
  rw [ec,neg_all hm.isUFormula,←show C = qqOr N b from rfl]
  exact (proof_empty _ _).mpr H

end
end PropSnd.NumeralRule.FinitePAProof
