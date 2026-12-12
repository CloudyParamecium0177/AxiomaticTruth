import PropSnd.NumeralRule.NativeD3Shape
import PropSnd.NumeralRule.NativeOpaqueCircuitProof
import PropSnd.NumeralRule.NativeDeductionMonoSpecialize

/-! Specializations of the two fixed standard PA proofs, with literal
targets checked before the internal recursion. -/
namespace PropSnd.NumeralRule.NativeD3PR
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram NativeDeductive
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open NativeDeductionMonoSpecialize PositiveHistory NativeFixedNormalize PropSnd.Definability
open private numP numP_exact from PropSnd.NumeralRule.NativeOpaqueCircuitProof
open private baseD3Body pa_normalD3OpenZero from PropSnd.NumeralRule.PositiveHistoryD3OpenBase
open private vectorZero_open from PropSnd.NumeralRule.PositiveHistoryOpenConsequenceZero
open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)

def zeroFormula : Sentence ℒₒᵣ := ∀' ∀' ∀' baseD3Body
def zeroNat : Nat := ⌜pa_normalD3OpenZero.get⌝
def transferFormula : Sentence ℒₒᵣ := ∀' ∀' transferMatrix
def transferNat : Nat := ⌜pa_transfer.get⌝

def zeroSeedP : Program :=
  .call NativeProofNumeralSpecialize.specializeState
    (.pair (.pair (.constant zeroNat) (.constant ⌜zeroFormula⌝)) .arg)

def transferState : Program :=
  .call specializeTwoP (.pair (.pair (.constant transferNat) (.constant ⌜transferFormula⌝))
    (.pair (numP (.fst .arg)) (numP (.snd .arg))))

private theorem seedOK (B : Sentence ℒₒᵣ) (h : (𝗣𝗔 : ArithmeticTheory) ⊢ B) :
    Proof (0:V) (↑(⌜h.get⌝ : Nat)) (↑(⌜B⌝ : Nat)) := by
  rw [proof_empty,FirstOrder.Sentence.coe_quote_eq_quote (V:=V) B,coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ)]
  exact proof_of_quote_proof (V:=V) h.get

private theorem zero_shape (K : V) :
    ((∀' ∀' (⌜baseD3Body⌝ : F V 3) : F V 1).subst ![SNum K]) = d3Open 0 K := by
  let B : F V 3 := ⌜baseD3Body⌝
  let k2 := (SNum K).bShift.bShift
  let v : Bootstrapping.SemitermVec V ℒₒᵣ 3 2 := ![#'0,#'1,k2]
  have eG : ((Bootstrapping.Semiterm.subst v)⨟ fun j => (⌜(![(#0 : ClosedSemiterm ℒₒᵣ 3),((0:ℕ) : ClosedSemiterm ℒₒᵣ 3),#2,#1] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 3)) = ![#'0,(SNum (0:V)).bShift.bShift,k2,#'1] := by
    funext j
    fin_cases j <;> simp [v,k2,SNum,successorNumeral_zero,Bootstrapping.Semiterm.bShift]
    apply Bootstrapping.Semiterm.ext
    simp [Bootstrapping.Arithmetic.zero,qqFunc_absolute,qqFuncN_eq_qqFunc]
  have eP : ((Bootstrapping.Semiterm.subst v)⨟ fun j => (⌜(![(#2 : ClosedSemiterm ℒₒᵣ 3),#1] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 3)) = ![k2,#'1] := by
    funext j; fin_cases j <;> simp [v]
  have eQ : ((Bootstrapping.Semiterm.subst v)⨟ fun j => (⌜(![(#2 : ClosedSemiterm ℒₒᵣ 3),#0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 3)) = ![k2,#'0] := by
    funext j; fin_cases j <;> simp [v]
  have hNum (w : Bootstrapping.Semiterm V ℒₒᵣ 2) :
      (SNum K).bShift.subst ![w] = k2 := by
    let vs : Bootstrapping.SemitermVec V ℒₒᵣ 1 2 := ![w]
    apply Bootstrapping.Semiterm.ext
    change termSubst ℒₒᵣ vs.val (termBShift ℒₒᵣ (successorNumeral K)) =
      termBShift ℒₒᵣ (termBShift ℒₒᵣ (successorNumeral K))
    simp only [successorNumeral_termBShift,successorNumeral_termSubst K vs.isSemitermVec]
  have he : B.subst v = d3OpenBody 0 K := by
    simp only [B,baseD3Body,LCWQIsoGödelQuote.imply,quoteSubst,d3OpenBody,
      vectorZero_open,Bootstrapping.Semiformula.substs_imp,Bootstrapping.Semiformula.substs_substs,
      eG,eP,eQ]
    simp [hNum]
    rfl
  have h : ((∀' ∀' B : F V 1).subst ![SNum K]) = (∀' ∀' B.subst v : Form V) := by
    simp [v,k2,Bootstrapping.SemitermVec.q]
  rw [he] at h
  exact h

attribute [local irreducible] NativeProofNumeralSpecialize.specializeState specializeTwoP

theorem zeroSeedP_checked (K : V) :
    Proof 0 (π₁ (zeroSeedP.eval K)) (d3Open 0 K).val := by
  let B : F V 1 := ∀' ∀' (⌜baseD3Body⌝ : F V 3)
  have e : (↑(⌜zeroFormula⌝ : Nat) : V) = ^∀ B.val :=
    (FirstOrder.Sentence.coe_quote_eq_quote (V:=V) zeroFormula).trans
      (by simp [zeroFormula,FirstOrder.Sentence.quote_eq,B,qqAll])
  have h : Proof 0 (zeroNat : V) (^∀ B.val) := by
    rw [←e]
    exact seedOK zeroFormula pa_normalD3OpenZero
  have hb : IsSemiformula ℒₒᵣ 1 B.val := by exact_mod_cast B.isSemiformula
  have hs := NativeProofNumeralSpecialize.specializeState_checked K hb h
  have he : substs1 ℒₒᵣ (successorNumeral K) B.val = (d3Open 0 K).val :=
    congrArg (fun f : Form V => f.val) (zero_shape K)
  simp only [zeroSeedP,Program.eval_call,Program.eval_pair,Program.eval_constant,Program.eval_arg,e]
  rw [←he,←hs.1]
  exact hs.2

theorem transferState_checked (i K : V) :
    let s := transferState.eval ⟪i,K⟫
    Proof 0 (π₁ s) (transferTarget i K).val ∧ π₂ s = (transferTarget i K).val := by
  let B : F V 2 := ⌜transferMatrix⌝
  have e : (↑(⌜transferFormula⌝ : Nat) : V) = (∀' ∀' B : Form V).val :=
    (FirstOrder.Sentence.coe_quote_eq_quote (V:=V) transferFormula).trans
      (by simp [transferFormula,FirstOrder.Sentence.quote_eq,B])
  have h : Proof 0 (transferNat : V) (∀' ∀' B : Form V).val := by
    rw [←e]
    exact seedOK transferFormula pa_transfer
  have hs := specializeTwoP_exact (transferNat:V) B (SNum i) (SNum K) h
  simp only [transferState,Program.eval_call,Program.eval_pair,Program.eval_constant,numP_exact,e,
    Program.eval_fst,Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair]
  exact ⟨hs.1 ▸ hs.2,hs.1⟩

end
end PropSnd.NumeralRule.NativeD3PR
