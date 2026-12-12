import PropSnd.NumeralRule.NativeLobBaseIntrospection

namespace PropSnd.NumeralRule.NativeLobBaseD3
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness NamedEncode
open NativeFixedNormalize NativeLobBaseIntrospection
open scoped LO.FirstOrder.Arithmetic
noncomputable section

def atZeroProgram : Program :=
  .call (Internal.atProgram namedProvability) (.pair .zero .arg)
def atZeroGraph : Semisentence ℒₒᵣ 3 := binaryApp atZeroProgram

private abbrev G0 : Semisentence ℒₒᵣ 3 := normalFormula atZeroGraph
private abbrev N0 : Semisentence ℒₒᵣ 2 := normalFormula (stage namedProvability 0)

def rankZeroD3 : Sentence ℒₒᵣ :=
  “∀ K p, !N0 K p → ∃ q, !G0 q K p ∧ !N0 K q”

theorem paRankZeroD3 : (𝗣𝗔 : ArithmeticTheory) ⊢ rankZeroD3 := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [rankZeroD3,models_iff]
  intro K p h
  have e0 : (fun i => FirstOrder.Semiterm.val (standardModel M) ![p,K] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 2), #0] i)) = ![K,p] := by
    funext i
    fin_cases i <;> rfl
  rw [e0] at h
  let q := Internal.atCode namedProvability 0 K p
  have e1 : (fun i => FirstOrder.Semiterm.val (standardModel M) ![q,p,K] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 3), #2, #1] i)) = ![q,K,p] := by
    funext i
    fin_cases i <;> rfl
  have e2 : (fun i => FirstOrder.Semiterm.val (standardModel M) ![q,p,K] Empty.elim
      (![ (#2 : ClosedSemiterm ℒₒᵣ 3), #0] i)) = ![K,q] := by
    funext i
    fin_cases i <;> rfl
  refine ⟨q, ?_, ?_⟩
  · rw [e1]
    apply (normalFormula_eval atZeroGraph ![q,K,p]).mpr
    simp [atZeroGraph,atZeroProgram,q]
  · rw [e2]
    exact (normalFormula_eval _ _).mpr
      (rankZero_introspection_named K p ((normalFormula_eval _ _).mp h))

end
end PropSnd.NumeralRule.NativeLobBaseD3
