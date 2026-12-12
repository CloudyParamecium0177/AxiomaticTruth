import PropSnd.NumeralRule.NativeJointExClosePR
import PropSnd.NumeralRule.PositiveHistoryD2JointTerminal
import PropSnd.NumeralRule.PositiveHistoryD3FreshNative

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram PositiveHistory
  NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
set_option maxHeartbeats 1400000
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev FTri (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev TTri (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :=
  Bootstrapping.Term V ℒₒᵣ
private def fs : Nat → Program
  | 0 => .arg
  | n+1 => .snd (fs n)
private def ff (n : Nat) : Program := .fst (fs n)
private def scopeP (S A : Program) : Program :=
  .ins (.call nativeNegProgram (.call freeP A)) (.call shiftSetP S)
private def closeP (S A d e : Program) : Program :=
  .call nativeJointExCloseP (.pair S (.pair A (.pair d e)))

/-- The three actual upper witnesses are discharged in reverse
order, using the same original contexts modulo literal set shift.
Inputs are S, three local matrices, and their four checked derivations. -/
def closeFreshJointScopesP : Program :=
  let S := ff 0
  let P := ff 1
  let Q := ff 2
  let H := ff 3
  let dP := ff 4
  let dQ := ff 5
  let dH := ff 6
  let dF := fs 7
  let S₁ := scopeP S P
  let S₂ := scopeP S₁ Q
  closeP S P dP (closeP S₁ Q dQ (closeP S₂ H dH dF))

theorem closeFreshJointScopesP_primrec : Primrec (Native.run closeFreshJointScopesP) :=
  Native.run_primrec _

private def scopeV (S A : V) : V :=
  insert (neg ℒₒᵣ (free ℒₒᵣ A)) (setShift ℒₒᵣ S)
private theorem scopeV_legal {S A : V} (hS : IsFormulaSet ℒₒᵣ S)
    (hA : IsSemiformula ℒₒᵣ 1 A) : IsFormulaSet ℒₒᵣ (scopeV S A) := by
  simp [scopeV,hA,hS]
open private free_neg from PropSnd.NumeralRule.NativeEqualityTransportQuantPR in
private theorem scopeV_eq {S A : V} (hA : IsSemiformula ℒₒᵣ 1 A) :
    scopeV S A = insert (free ℒₒᵣ (neg ℒₒᵣ A)) (setShift ℒₒᵣ S) := by
  rw [free_neg hA]
  rfl
private theorem scopeP_eval (S A : Program) (x : V) (hS : IsFormulaSet ℒₒᵣ (S.eval x))
    (hA : IsSemiformula ℒₒᵣ 1 (A.eval x)) :
    (scopeP S A).eval x = scopeV (S.eval x) (A.eval x) := by
  have e : nativeNegProgram.eval (free ℒₒᵣ (A.eval x)) = neg ℒₒᵣ (free ℒₒᵣ (A.eval x)) :=
    nativeNegCode_exact hA.free.isUFormula
  simp [scopeP,scopeV,freeP_exact hA,shiftSetP_exact _ hS,e]

attribute [local irreducible] scopeP freeP shiftSetP nativeNegProgram nativeJointExCloseP in
theorem closeFreshJointScopesP_checked (i K : V) (p q r : TTri V) (S dP dQ dH dF : V)
    (hS : IsFormulaSet ℒₒᵣ S)
    (hP : PA.DerivationOf dP (insert (d3FreshBranch i K p).val S))
    (hQ : let S₁ := scopeV S (d3FreshBody i K p).val
          PA.DerivationOf dQ (insert (d3FreshBranch i K q.shift).val S₁))
    (hH : let S₁ := scopeV S (d3FreshBody i K p).val
          let S₂ := scopeV S₁ (d3FreshBody i K q.shift).val
          PA.DerivationOf dH (insert
            (openJointTerminal (SNum K) r.shift.shift
              (Bootstrapping.Semiterm.fvar 1) (Bootstrapping.Semiterm.fvar 0)).val S₂))
    (hF : let S₁ := scopeV S (d3FreshBody i K p).val
          let S₂ := scopeV S₁ (d3FreshBody i K q.shift).val
          let H := openJointTerminalBody (SNum K) r.shift.shift
            (Bootstrapping.Semiterm.fvar 1) (Bootstrapping.Semiterm.fvar 0)
          PA.DerivationOf dF (scopeV S₂ H.val)) :
    let P := d3FreshBody i K p
    let Q := d3FreshBody i K q.shift
    let H := openJointTerminalBody (SNum K) r.shift.shift (Bootstrapping.Semiterm.fvar 1) (Bootstrapping.Semiterm.fvar 0)
    PA.DerivationOf (closeFreshJointScopesP.eval ⟪S,P.val,Q.val,H.val,dP,dQ,dH,dF⟫) S := by
  intro P Q H
  let S₁ := scopeV S P.val
  let S₂ := scopeV S₁ Q.val
  have hp := P.isSemiformula_one
  have hq := Q.isSemiformula_one
  have hh := H.isSemiformula_one
  have hS₁ := scopeV_legal hS hp
  have hS₂ := scopeV_legal hS₁ hq
  change PA.DerivationOf dF (scopeV S₂ H.val) at hF
  rw [scopeV_eq hh] at hF
  let d₂ := nativeJointExCloseP.eval ⟪S₂,H.val,dH,dF⟫
  have hd₂ : PA.DerivationOf d₂ S₂ := nativeJointExCloseP_checked hS₂ hh hH hF
  have h₂ : PA.DerivationOf d₂ (insert (free ℒₒᵣ (neg ℒₒᵣ Q.val)) (setShift ℒₒᵣ S₁)) := by
    rw [←scopeV_eq hq]; exact hd₂
  let d₁ := nativeJointExCloseP.eval ⟪S₁,Q.val,dQ,d₂⟫
  have hd₁ : PA.DerivationOf d₁ S₁ := nativeJointExCloseP_checked hS₁ hq hQ h₂
  have h₁ : PA.DerivationOf d₁ (insert (free ℒₒᵣ (neg ℒₒᵣ P.val)) (setShift ℒₒᵣ S)) := by
    rw [←scopeV_eq hp]; exact hd₁
  have hd₀ := nativeJointExCloseP_checked hS hp hP h₁
  let x : V := ⟪S,P.val,Q.val,H.val,dP,dQ,dH,dF⟫
  have e₁ : (scopeP (ff 0) (ff 1)).eval x = S₁ := by
    rw [scopeP_eval _ _ x (by simpa [ff,fs,x] using hS) (by simp [ff,fs,x])]
    simp [ff,fs,x,S₁]
  have e₂ : (scopeP (scopeP (ff 0) (ff 1)) (ff 2)).eval x = S₂ := by
    rw [scopeP_eval _ _ x (by rw [e₁]; exact hS₁) (by simp [ff,fs,x]),e₁]
    simp [ff,fs,x,S₂]
  change PA.DerivationOf (closeFreshJointScopesP.eval x) S
  have e : closeFreshJointScopesP.eval x = nativeJointExCloseP.eval ⟪S,P.val,dP,d₁⟫ := by
    simp only [closeFreshJointScopesP,closeP,Program.eval_call,Program.eval_pair,e₁,e₂]
    simp [ff,fs,x,d₁,d₂]
  rw [e]
  exact hd₀

end
end PropSnd.NumeralRule.NativeJointTerminal

