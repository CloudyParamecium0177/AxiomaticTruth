import PropSnd.NumeralRule.NativeD3Shape
import PropSnd.NumeralRule.NativeDeductiveTarget
import PropSnd.NumeralRule.NativeVectorSubstitution
import PropSnd.NumeralRule.NativeOpaqueCircuitProof

/-! Unconditional target program for open D3. The same two-bound-variable
payload is also used for the ordinary consequence premise. -/
namespace PropSnd.NumeralRule.NativeD3PR
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram NativeDeductive
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open NativeDeductionMonoShape NativeFixedNormalize PositiveHistory
open private arr adj from PropSnd.NumeralRule.NativeLiteralPairProof
open NativeVectorSubstitution
private def quoteNat {n : Nat} (B : Semisentence ℒₒᵣ n) : Nat := ⌜B⌝

private def mkSubst {n : Nat} (B : Semisentence ℒₒᵣ n) (w : Program) : Program :=
  .call vectorSubstP (.pair w (.constant (quoteNat B)))

private theorem mkSubst_exact {n k : Nat} (B : Semisentence ℒₒᵣ n) (w : Program) (inp : V)
    (u : Bootstrapping.SemitermVec V ℒₒᵣ n k) (e : w.eval inp = u.val) :
    (mkSubst B w).eval inp = ((⌜B⌝ : F V n).subst u).val := by
  have eb : (↑(quoteNat B) : V) = (⌜B⌝ : F V n).val :=
    FirstOrder.Sentence.coe_quote_eq_quote (V:=V) B
  have H := vectorSubstOut_exact u.isSemitermVec (⌜B⌝ : F V n).isSemiformula.isUFormula
  simp only [mkSubst,Program.eval_call,Program.eval_pair,Program.eval_constant,e,eb]
  exact H


open private numP numP_exact from PropSnd.NumeralRule.NativeOpaqueCircuitProof
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)

private def bound (j : Nat) : Program := .plus (.pair .zero (.constant j)) .one
private def aSlots : Program := arr [bound 0,numP (.fst .arg),numP (.snd .arg),bound 1]
private def cSlots : Program := arr [numP (.snd .arg),bound 1,bound 0]
def aHoleP : Program := mkSubst AG aSlots
def cHoleP : Program := mkSubst HC cSlots

theorem aHoleP_exact (i K : V) : aHoleP.eval ⟪i,K⟫ = (atHole i K).val := by
  let v : Bootstrapping.SemitermVec V ℒₒᵣ 4 2 := ![#'0,nu i,nu K,#'1]
  have e : aSlots.eval ⟪i,K⟫ = v.val := by
    simp [aSlots,arr,adj,bound,numP_exact,v,nu,←adjoin_def]
    exact ⟨rfl,rfl⟩
  exact mkSubst_exact AG aSlots _ v e

theorem cHoleP_exact (i K : V) :
    cHoleP.eval ⟪i,K⟫ = ((⌜HC⌝ : F V 3).subst (![nu K,#'1,#'0] : Bootstrapping.SemitermVec V ℒₒᵣ 3 2)).val := by
  let v : Bootstrapping.SemitermVec V ℒₒᵣ 3 2 := ![nu K,#'1,#'0]
  have e : cSlots.eval ⟪i,K⟫ = v.val := by
    simp [cSlots,arr,adj,bound,numP_exact,v,nu,←adjoin_def]
    exact ⟨rfl,rfl⟩
  exact mkSubst_exact HC cSlots _ v e

private def mkImp (a b : Program) : Program :=
  .plus (.pair (.constant 5) (.pair (.call nativeNegProgram a) b)) .one
def boxedForm (guard : Program) : Program :=
  let p := Program.call bindP (.pair .one .arg)
  let q := Program.call bindP (.pair .zero .arg)
  .call nativeAllTargetP (.call nativeAllTargetP (mkImp guard (mkImp p q)))

attribute [local irreducible] bindP nativeNegProgram nativeAllTargetP in
theorem boxedForm_exact (guard : Program) (i K : V) (G : F V 2) (he : guard.eval ⟪i,K⟫ = G.val) :
    (boxedForm guard).eval ⟪i,K⟫ =
      (∀' ∀' (G ➝ (rankPayload i K).subst ![#'1] ➝ (rankPayload i K).subst ![#'0]) : Form V).val := by
  have e₀ := bindP_exact i K 0
  have e₁ := bindP_exact i K 1
  simp only [Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one] at e₀ e₁
  have en (p : F V 2) : nativeNegProgram.eval p.val = neg ℒₒᵣ p.val :=
    nativeNegCode_exact p.isSemiformula.isUFormula
  simp only [boxedForm,mkImp,Program.eval_call,Program.eval_pair,Program.eval_one,Program.eval_zero,
    Program.eval_arg,Program.eval_plus,Program.eval_constant,nativeAllTargetP_exact,he,e₀,e₁,en,
    Bootstrapping.Semiformula.val_all,Bootstrapping.Semiformula.val_imp,Bootstrapping.imp,qqOr]
  rfl

def openTargetP := boxedForm aHoleP
def closureTargetP := boxedForm cHoleP

theorem openTargetP_exact (i K : V) :
    openTargetP.eval ⟪i,K⟫ = (d3Open i K).val := by
  rw [openTargetP,boxedForm_exact _ _ _ _ (aHoleP_exact i K)]
  have e (a : V) : SNum a = nu a := rfl
  simp only [d3Open,d3OpenBody,e,nu_bShift,atHole]
  rfl

theorem closureTargetP_exact (i K : V) :
    closureTargetP.eval ⟪i,K⟫ = (closure i K).val :=
  boxedForm_exact _ _ _ _ (cHoleP_exact i K)

end
end PropSnd.NumeralRule.NativeD3PR
