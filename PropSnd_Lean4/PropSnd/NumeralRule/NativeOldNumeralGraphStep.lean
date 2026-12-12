import PropSnd.NumeralRule.NativeLiteralVectorImpTarget
import PropSnd.NumeralRule.NativeMPState
import PropSnd.NumeralRule.NativeLobOpaqueGraphFactor
import PropSnd.NumeralRule.NativeLiteralMulAddGraph
import PropSnd.NumeralRule.FinitePAProofEmpty

namespace PropSnd.NumeralRule.NativeOldNumeralGraph
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic NativeLobOpaqueDiagonal
open scoped LO.FirstOrder.Arithmetic
noncomputable section

def G : Semisentence ℒₒᵣ 2 := oldNumeralP.graph.val

theorem G_eval {M : Type} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔] (y x : M) :
    Semiformula.Evalbm M ![y,x] G ↔ y = Code.num x := by
  simpa only [G,oldNumeralP_exact] using ((Program.impl oldNumeralP).spec.iff (v := ![y,x]))

attribute [local irreducible] G

def base : Sentence ℒₒᵣ := “!G 0 0”

open NativeLiteralVectorImp (tagNumeral)
open private lit_eval from PropSnd.NumeralRule.NativeLiteralVectorImpArithmetic
open private tagNumeral_inst subst_quote_closed from PropSnd.NumeralRule.NativeLiteralVectorImpTarget
def body : Semisentence ℒₒᵣ 3 :=
  “z x y. !NativeLiteralMulAddGraph.graph z y !!(tagNumeral 4) !!(tagNumeral 2) → !G y x → !G z (x+1)”

def closure : Sentence ℒₒᵣ := ∀' ∀' ∀' body

private theorem env2 {M : Type} [ORingStructure M] (u : Fin 2 → M) :
    (fun i => FirstOrder.Semiterm.val (standardModel M) u Empty.elim (![ #0, #1 ] i)) = u := by
  funext i
  fin_cases i <;> simp

theorem pa_base : (𝗣𝗔 : ArithmeticTheory) ⊢ base := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [base,models_iff]
  have e : (fun i => FirstOrder.Semiterm.val (standardModel M) ![] Empty.elim
      (![‘0’,‘0’] i)) = ![(0:M),0] := by
    funext i
    fin_cases i <;> simp
  rw [e]
  exact (G_eval 0 0).mpr (by simp [Code.num])

theorem pa_closure : (𝗣𝗔 : ArithmeticTheory) ⊢ closure := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [closure,body,models_iff]
  intro y x z h₁ h₂
  have e₁ : (fun i => FirstOrder.Semiterm.val (standardModel M) ![z,x,y] Empty.elim
      (![#0,#2,tagNumeral 4,tagNumeral 2] i)) = ![z,y,4,2] := by
    funext i
    fin_cases i <;> simp [lit_eval, Nat.cast_ofNat]
  have e₂ : (fun i => FirstOrder.Semiterm.val (standardModel M) ![z,x,y] Empty.elim
      (![ #2, #1 ] i)) = ![y,x] := by
    funext i
    fin_cases i <;> simp
  have e₃ : (fun i => FirstOrder.Semiterm.val (standardModel M) ![z,x,y] Empty.elim
      (![#0,‘(#1 + 1)’] i)) = ![z,x+1] := by
    funext i
    fin_cases i <;> simp
  rw [e₁] at h₁
  rw [e₂] at h₂
  rw [e₃]
  have h := (NativeLiteralMulAddGraph.graph_read z y 4 2).mp h₁
  have hy := (G_eval y x).mp h₂
  apply (G_eval z (x+1)).mpr
  rw [h,hy,show Code.num (x+1) = Code.succ (Code.num x) from Code.shift_succ x 0]
  simp [Code.succ,mul_comm]

end
end PropSnd.NumeralRule.NativeOldNumeralGraph
