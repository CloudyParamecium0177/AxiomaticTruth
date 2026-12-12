import PropSnd.NumeralRule.NativeMonoZeroSeed
import PropSnd.NumeralRule.NativeFixedFormulaQuote
import PropSnd.NumeralRule.NativeDeductionRangeMonotone
import PropSnd.NumeralRule.NativeProofNumeralSpecialize

namespace PropSnd.NumeralRule.NativeMonoZeroShape
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeProofNumeralSpecialize NativeMonoZeroSeed NativeOpenRankMono
open NativeDeductionRangeMonotone WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4500
set_option maxHeartbeats 1200000

private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
local notation "N" => NativeProofNumeralSpecialize.SNum
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
open NamedEncode NativeAbstraction NativeFixedNormalize PropSnd.Definability PropSnd.Arithmetic.Code PropSnd.Witness
private theorem quoteSubst (p : Semisentence ℒₒᵣ n) (ts : Fin n → ClosedSemiterm ℒₒᵣ m) :
    (⌜p ⇜ ts⌝ : Bootstrapping.Semiformula V ℒₒᵣ m) =
      (⌜p⌝ : Bootstrapping.Semiformula V ℒₒᵣ n).subst (fun j => ⌜ts j⌝) := by
  simp only [FirstOrder.Sentence.typed_quote_def,FirstOrder.Semiformula.coe_subst_eq_subst_coe,
    FirstOrder.Semiformula.typed_quote_substs]
  rfl

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
private theorem vectorZero_open (K : V) :
    oneMatrix 0 (Internal.template vectorNamedProvability 0 K) =
      (⌜Z⌝ : F V 2).subst ![(SNum K).bShift,#'0] := by
  apply Bootstrapping.Semiformula.ext
  change capFormula 0 [0] (encodeFormula (Internal.template vectorNamedProvability 0 K)) = _
  rw [Internal.template_zero]
  apply encode_qf_captured
  · intro i
    fin_cases i
    · exact Or.inl ⟨K,rfl⟩
    · exact Or.inr ⟨0,by simp [bname],rfl⟩
  · intro i
    fin_cases i
    · change termBShift ℒₒᵣ (SNum K).val = capTerm 0 [0] (encodeTerm (num K))
      simp [SNum,encode_numeral]
    · simp [capTerm,Bootstrapping.Semiterm.bvar]

def zeroTarget (K v : V) : F V 0 :=
  (⌜core⌝ : F V 3).subst ![N (concat K v),N v,N K]

theorem zeroTarget_exact (K v : V) : (zeroTarget K v).val = monoTarget 0 K (concat K v) := by
  let ts : Bootstrapping.SemitermVec V ℒₒᵣ 3 0 := ![N (concat K v),N v,N K]
  let t : Bootstrapping.SemitermVec V ℒₒᵣ 4 1 := ts.q
  have eP : ((Bootstrapping.Semiterm.subst t)⨟ fun j => (⌜(![(#3 : ClosedSemiterm ℒₒᵣ 4),#0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![(N K).bShift,#'0] := by
    funext j; fin_cases j <;> simp [t,ts,Bootstrapping.SemitermVec.q]
  have eQ : ((Bootstrapping.Semiterm.subst t)⨟ fun j => (⌜(![(#1 : ClosedSemiterm ℒₒᵣ 4),#0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![(N (concat K v)).bShift,#'0] := by
    funext j; fin_cases j <;> simp [t,ts,Bootstrapping.SemitermVec.q]
  have ec : (⌜core⌝ : F V 3) = ∀' (⌜(“!Z #3 #0 → !Z #1 #0” : Semisentence ℒₒᵣ 4)⌝ : F V 4) := by
    apply Bootstrapping.Semiformula.ext
    simp [core]
  have e (a : V) : rankMatrix vectorNamedProvability 0 a =
      (⌜Z⌝ : F V 2).subst ![(N a).bShift,#'0] := vectorZero_open a
  have ht : zeroTarget K v = ∀' (rankMatrix vectorNamedProvability 0 K ➝
      rankMatrix vectorNamedProvability 0 (concat K v)) := by
    simp only [zeroTarget,ec,Bootstrapping.Semiformula.substs_all]
    change (∀' ((⌜(“!Z #3 #0 → !Z #1 #0” : Semisentence ℒₒᵣ 4)⌝ : F V 4).subst t)) = _
    simp only [LCWQIsoGödelQuote.imply,quoteSubst,Bootstrapping.Semiformula.substs_imp,
      Bootstrapping.Semiformula.substs_substs,eP,eQ,e]
  rw [ht]
  rfl


#print axioms zeroTarget_exact
end
end PropSnd.NumeralRule.NativeMonoZeroShape
