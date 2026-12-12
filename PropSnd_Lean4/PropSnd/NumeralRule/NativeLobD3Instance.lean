import PropSnd.NumeralRule.NativeLobFixedInstances
import PropSnd.NumeralRule.NativeRankOneTransport

namespace PropSnd.NumeralRule.NativeLobD3Instance
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness NamedEncode
open NativeFixedNormalize NativeLobBaseD3 NativeLobFixedInstances NativeLobBaseIntrospection
open scoped LO.FirstOrder.Arithmetic
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1200000

private abbrev P : Semisentence ℒₒᵣ 2 := normalFormula (stage namedProvability 0)
private abbrev J : Semisentence ℒₒᵣ 3 := normalFormula atZeroGraph

private def d3Matrix : Semisentence ℒₒᵣ 3 :=
  “q p K. !J q K p → !P K p → !P K q”

private theorem paD3Matrix : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' d3Matrix := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [d3Matrix,models_iff]
  intro K p q hG hP
  have gV : (fun i => FirstOrder.Semiterm.val (standardModel M) ![q,p,K] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 3),#2,#1] i)) = ![q,K,p] := by
    funext i
    fin_cases i <;> rfl
  have vP : (fun i => FirstOrder.Semiterm.val (standardModel M) ![q,p,K] Empty.elim
      (![ (#2 : ClosedSemiterm ℒₒᵣ 3),#1] i)) = ![K,p] := by
    funext i
    fin_cases i <;> rfl
  have vQ : (fun i => FirstOrder.Semiterm.val (standardModel M) ![q,p,K] Empty.elim
      (![ (#2 : ClosedSemiterm ℒₒᵣ 3),#0] i)) = ![K,q] := by
    funext i
    fin_cases i <;> rfl
  rw [gV] at hG
  rw [vP] at hP
  rw [vQ]
  have e : q = Internal.atCode namedProvability 0 K p := by
    have h := (normalFormula_eval atZeroGraph ![q,K,p]).mp hG
    simpa [atZeroGraph,atZeroProgram] using h
  subst q
  exact (normalFormula_eval _ _).mpr
    (rankZero_introspection_named K p ((normalFormula_eval _ _).mp hP))

open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport in
theorem literalD3Instance (K p : V) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      N0 K p ➝ N0 K (Internal.atCode namedProvability 0 K p) := by
  let q := Internal.atCode namedProvability 0 K p
  have hf : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      (⌜∀' ∀' ∀' d3Matrix⌝ : Bootstrapping.Formula V ℒₒᵣ) :=
    (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)).mpr
      ⟨⌜paD3Matrix.get⌝,proof_of_quote_proof _⟩
  have hf' : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      ∀' ∀' ∀' (⌜d3Matrix⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3) := by simpa using hf
  have hi : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ G0 q K p ➝ N0 K p ➝ N0 K q := by
    simpa [d3Matrix,G0,N0,quoteSubst,Bootstrapping.Semiformula.substs_substs,
      FirstOrder.Semiterm.empty_typed_quote_bvar,Matrix.comp_vecCons',Matrix.vecHead,Matrix.vecTail,Fin.succ]
      using TProof.specialize₃! hf' (SNum q) (SNum p) (SNum K)
  exact hi ⨀! G0_instance K p

end
end PropSnd.NumeralRule.NativeLobD3Instance
